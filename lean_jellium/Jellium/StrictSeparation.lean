/-
  Jellium.StrictSeparation
  ========================
  Conditional Strict Separation Gate for 3D classical Coulomb jellium
  (unit background density, kernel `1/r`, pure radial positive-type integrable-deficit class).

  Combines:
    - `Jellium.OrderedField`: abstract linearly ordered field interface & concave quadratic corner bound
    - `Jellium.GuardedPeeling`: Lemma 4 (`angular_corners_bound`), Musin–Tarasov thresholds,
      and Theorem 5 (`guarded_layer_peeling`)
    - `Jellium.SmoothingAndPairing`: `sinc^4` cone preservation, exact quadratic smoothing
      loss bound, algebraic pairing lower bound, and abstract `strict_separation_theorem`
    - `Jellium.Bernstein`: exact de Casteljau evaluation, outward rounding, subdivision & `BTree` soundness
    - `Jellium.Certificates`: kernel-verified Delsarte k=15/16 rounded-down Bernstein nonnegativity,
      four-colour Gram inequalities, numerical Ramsey recurrence `ramseyRec 3 4 = 10` (giving
      sufficient bound `R(3,4) ≤ 10`), and exact normalized band/energy arithmetic for the
      degree-168 guarded physical screen (`physical_screen168.json`): `1448089485043 / 10^12`.

  Zero `sorry`, zero `native_decide`, zero external dependencies.
-/

import Jellium.OrderedField
import Jellium.GuardedPeeling
import Jellium.SmoothingAndPairing
import Jellium.Bernstein
import Jellium.Certificates

namespace Jellium
namespace StrictSeparation

open OrdField
open SmoothingAndPairing
open Certificates

/-- Certified endpoint ticks (denominator `10^12`) matching the companion referee supplement
    (`verify_all.py`). -/
def tickDen : Nat := 1000000000000
def primaryPhysicalTicks : Nat := 1448089485043
def dualObstructionTicks : Nat := 1448091799880
def pureComparisonTicks  : Nat := 1448106254110

/-- **Exact Integer Endpoint Gate (Primary Degree-168 Screen)**:
    `1448089485043 < 1448091799880 ≤ 1448106254110` with exact separation margin `+2,314,837` ticks. -/
theorem exact_endpoint_gate_primary :
    primaryPhysicalTicks < dualObstructionTicks ∧
    dualObstructionTicks ≤ pureComparisonTicks ∧
    dualObstructionTicks - primaryPhysicalTicks = 2314837 := by
  decide

section OrderedFieldInstantiation

variable {F : Type u} [OrdField F]

/-- Lift a tick count `n` to `ofNatF n / ofNatF tickDen` in any linearly ordered field `F`. -/
def ticksToF (n : Nat) : F :=
  ofNatF n / ofNatF tickDen

theorem ticksToF_lt {a b : Nat} (h : a < b) : (ticksToF a : F) < ticksToF b := by
  unfold ticksToF
  have hden : (0 : F) < ofNatF tickDen := ofNatF_pos (by decide)
  have hab : (ofNatF a : F) < ofNatF b := ofNatF_lt_ofNatF h
  rw [lt_iff_le_not_le]
  constructor
  · exact div_le_div_of_nonneg_right (le_of_lt hab) hden
  · intro hle
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hden)
    rw [div_eq_mul_inv (ofNatF b), mul_assoc, mul_comm (1 / ofNatF tickDen),
        mul_inv_cancel _ (ne_of_gt hden), mul_one,
        div_eq_mul_inv (ofNatF a), mul_assoc, mul_comm (1 / ofNatF tickDen),
        mul_inv_cancel _ (ne_of_gt hden), mul_one] at h1
    exact not_le_of_lt hab h1

theorem ticksToF_sub {a b : Nat} (h : a ≤ b) :
    (ticksToF b : F) - ticksToF a = ticksToF (b - a) := by
  unfold ticksToF
  rw [div_eq_mul_inv (ofNatF b), div_eq_mul_inv (ofNatF a), ← sub_mul, ← div_eq_mul_inv]
  apply congrArg (fun z => z / ofNatF tickDen)
  have hadd : b = (b - a) + a := by omega
  have hsub : (ofNatF b : F) - ofNatF a = ofNatF (b - a) := by
    rw [hadd, ofNatF_add, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    exact congrArg ofNatF (by omega)
  rw [hsub]

/-- **Conditional Strict Separation Comparison (Primary Degree-168 Certificate, over any `OrdField F`)**:
    Given:
      - `h_upper`: the many-body jellium energy satisfies `-e_Jel ≤ 1.448089485043`,
      - `h_lower`: every admissible pure radial positive-type integrable-deficit screen `f`
        satisfies `1.448091799880 ≤ J(f)`,
    then EVERY admissible `f` is strictly separated from `-e_Jel` by at least `+2,314,837 / 10^12`:
      `-e_Jel < J(f)` and `2314837 / 10^12 ≤ J(f) - (-e_Jel)`. -/
theorem strict_separation_primary {α : Type v}
    (Admissible : α → Prop) (J : α → F) (neg_e_Jel : F)
    (h_upper : neg_e_Jel ≤ ticksToF primaryPhysicalTicks)
    (h_lower : ∀ f, Admissible f → ticksToF dualObstructionTicks ≤ J f) :
    ∀ f, Admissible f →
      neg_e_Jel < J f ∧ ticksToF 2314837 ≤ J f - neg_e_Jel := by
  have hgap : (ticksToF primaryPhysicalTicks : F) < ticksToF dualObstructionTicks :=
    ticksToF_lt exact_endpoint_gate_primary.1
  have hmain := strict_separation_theorem Admissible J neg_e_Jel
    (ticksToF primaryPhysicalTicks) (ticksToF dualObstructionTicks) h_upper h_lower hgap
  intro f hf
  have ⟨hstrict, hmargin⟩ := hmain.2 f hf
  rw [ticksToF_sub (Nat.le_of_lt exact_endpoint_gate_primary.1),
      exact_endpoint_gate_primary.2.2] at hmargin
  exact ⟨hstrict, hmargin⟩

end OrderedFieldInstantiation

end StrictSeparation
end Jellium
