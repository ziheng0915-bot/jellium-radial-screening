/-
  Jellium.SmoothingAndPairing
  ===========================
  Formal Lean 4 (v4.16.0, zero external dependencies, zero `sorry`) verification of
  the analytic-algebraic steps for 3D classical Coulomb jellium radial screening:
    1. `sinc4_real_cone_preserved`:
       If `0 ≤ 1 + h` and `0 ≤ s ≤ 1`, then `0 ≤ 1 + s * h`.
       (Multiplying `h(r)` by `sinc(ε r)^4 ∈ [0, 1]` preserves `1 + h_ε(r) ≥ 0`.)
    2. `symm_smoothing_loss_id` and `symm_smoothing_loss_bound`:
       For `q > 0`, `δ ≥ 0` with `2 δ² ≤ q²`, and `-δ ≤ t ≤ δ`:
         `(q/(q + t) + q/(q - t)) / 2 - 1 = t² / (q² - t²) ≤ 2 δ² / q²`.
       (Exact quadratic Coulomb smoothing energy-loss bound.)
    3. `pairing_identity_lower_bound`:
       If `2 * (J + E) = I_real + I_spec` with `I_real ≥ 0` and `I_spec ≥ 0`, then `-E ≤ J`.
    4. `strict_separation_theorem`:
       If `neg_e_Jel ≤ C_MB`, `∀ f, Admissible f → C_obs ≤ J f`, and `C_MB < C_obs`,
       then `∀ f, Admissible f → neg_e_Jel < J f` with quantitative separation
       `C_obs - C_MB ≤ J f - neg_e_Jel` and `0 < C_obs - C_MB`.
-/

import Jellium.OrderedField

namespace Jellium
namespace SmoothingAndPairing

open OrdField

section CoreTheorems

variable {F : Type u} [OrdField F]

/-- **Cone Preservation under `sinc^4` Real-Space Multiplication**:
    If `0 ≤ 1 + h` (i.e. `h ≥ -1`) and `0 ≤ s ≤ 1`, then `0 ≤ 1 + s * h`. -/
theorem sinc4_real_cone_preserved {h s : F}
    (hh : 0 ≤ 1 + h) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1 + s * h := by
  have hid : 1 + s * h = (1 - s) + s * (1 + h) := by
    rw [left_distrib, mul_one, sub_eq_add_neg, add_assoc, ← add_assoc (-s) s (s * h),
        neg_add_cancel, zero_add]
  rw [hid]
  exact add_nonneg (sub_nonneg_of_le hs1) (mul_nonneg hs0 hh)

/-- **Difference of Squares Identity**: `(q + t) * (q - t) = q² - t²`. -/
theorem mul_add_sub_sq (q t : F) : (q + t) * (q - t) = q * q - t * t := by
  rw [right_distrib, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [mul_comm t q]
  calc (q * q + -(q * t)) + (q * t + -(t * t))
      = (q * q + -(t * t)) + (-(q * t) + q * t) := by
          rw [add_comm (q * t) (-(t * t)), add_add_add_comm]
    _ = q * q + -(t * t) := by rw [neg_add_cancel, add_zero]

/-- **Helper**: if `a ≤ b` and `0 ≤ a + b` then `a² ≤ b²` (in particular `-δ ≤ t ≤ δ → t² ≤ δ²`). -/
theorem sq_le_sq_of_abs_le {t δ : F} (hlo : -δ ≤ t) (hhi : t ≤ δ) : t * t ≤ δ * δ := by
  have h1 : 0 ≤ δ - t := sub_nonneg_of_le hhi
  have h2 : 0 ≤ δ + t := by
    have := sub_nonneg_of_le hlo
    rwa [sub_eq_add_neg, neg_neg, add_comm] at this
  have hmul : 0 ≤ (δ + t) * (δ - t) := mul_nonneg h2 h1
  rw [mul_add_sub_sq] at hmul
  exact le_of_sub_nonneg hmul

/-- **Exact Symmetrized Reciprocal Identity**:
    For `q + t ≠ 0` and `q - t ≠ 0`:
      `(q / (q + t) + q / (q - t)) / 2 - 1 = (t * t) / (q * q - t * t)`. -/
theorem symm_smoothing_loss_id {q t : F} (hqp : q + t ≠ 0) (hqm : q - t ≠ 0) :
    (q / (q + t) + q / (q - t)) / (1 + 1) - 1 = (t * t) / (q * q - t * t) := by
  have h2_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have h2_ne : (1 + 1 : F) ≠ 0 := ne_of_gt h2_pos
  have hdenom_eq : (q + t) * (q - t) = q * q - t * t := mul_add_sub_sq q t
  have hdenom_ne : q * q - t * t ≠ 0 := by
    intro h0
    rw [← hdenom_eq] at h0
    have h1 : (1 / (q + t)) * ((q + t) * (q - t)) = (1 / (q + t)) * 0 :=
      congrArg (fun z => (1 / (q + t)) * z) h0
    rw [← mul_assoc, mul_comm (1 / (q + t)) (q + t), mul_inv_cancel (q + t) hqp,
        one_mul, mul_zero] at h1
    exact hqm h1
  -- Show both sides multiplied by (1 + 1) * (q * q - t * t) are equal!
  have hprod_ne : (1 + 1) * (q * q - t * t) ≠ 0 := by
    intro h0
    have h1 : (1 / (1 + 1)) * ((1 + 1) * (q * q - t * t)) = (1 / (1 + 1)) * 0 :=
      congrArg (fun z => (1 / (1 + 1)) * z) h0
    rw [← mul_assoc, mul_comm (1 / (1 + 1)) (1 + 1), mul_inv_cancel (1 + 1) h2_ne,
        one_mul, mul_zero] at h1
    exact hdenom_ne h1
  -- First compute q/(q+t) + q/(q-t) = (2 * q²) / (q² - t²)
  have hsum : q / (q + t) + q / (q - t) = ((1 + 1) * (q * q)) / (q * q - t * t) := by
    -- Multiply both sides by (q + t) * (q - t) = q² - t²
    have hmul : (q / (q + t) + q / (q - t)) * (q * q - t * t) = (1 + 1) * (q * q) := by
      rw [← hdenom_eq, right_distrib]
      have ha : (q / (q + t)) * ((q + t) * (q - t)) = q * (q - t) := by
        rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (1 / (q + t)) (q + t) (q - t),
            mul_comm (1 / (q + t)) (q + t), mul_inv_cancel (q + t) hqp, one_mul]
      have hb : (q / (q - t)) * ((q + t) * (q - t)) = q * (q + t) := by
        rw [div_eq_mul_inv, mul_comm (q + t) (q - t), mul_assoc,
            ← mul_assoc (1 / (q - t)) (q - t) (q + t),
            mul_comm (1 / (q - t)) (q - t), mul_inv_cancel (q - t) hqm, one_mul]
      rw [ha, hb, mul_sub, left_distrib, sub_eq_add_neg]
      calc (q * q + -(q * t)) + (q * q + q * t)
          = (q * q + q * q) + (-(q * t) + q * t) := by rw [add_add_add_comm]
        _ = q * q + q * q := by rw [neg_add_cancel, add_zero]
        _ = (1 + 1) * (q * q) := by rw [right_distrib, one_mul]
    have hdiv := congrArg (fun z => z / (q * q - t * t)) hmul
    dsimp only at hdiv
    rw [div_eq_mul_inv ((q / (q + t) + q / (q - t)) * (q * q - t * t)),
        mul_assoc, mul_inv_cancel (q * q - t * t) hdenom_ne, mul_one] at hdiv
    exact hdiv
  rw [hsum]
  -- Simplify (((1+1)*(q*q)) / (q²-t²)) / (1+1) = (q*q) / (q²-t²)
  have hhalf : (((1 + 1) * (q * q)) / (q * q - t * t)) / (1 + 1) = (q * q) / (q * q - t * t) := by
    rw [div_eq_mul_inv (((1 + 1) * (q * q)) / (q * q - t * t)),
        div_eq_mul_inv ((1 + 1) * (q * q)), div_eq_mul_inv (q * q)]
    calc (1 + 1) * (q * q) * (1 / (q * q - t * t)) * (1 / (1 + 1))
        = ((1 + 1) * (1 / (1 + 1))) * ((q * q) * (1 / (q * q - t * t))) := by
            rw [mul_assoc ((1 + 1) * (q * q)), mul_comm (1 / (q * q - t * t)) (1 / (1 + 1)),
                ← mul_assoc ((1 + 1) * (q * q)), mul_assoc (1 + 1) (q * q),
                mul_comm (q * q) (1 / (1 + 1)), ← mul_assoc (1 + 1) (1 / (1 + 1)),
                mul_assoc ((1 + 1) * (1 / (1 + 1)))]
      _ = q * q * (1 / (q * q - t * t)) := by
            rw [mul_inv_cancel (1 + 1) h2_ne, one_mul]
  rw [hhalf]
  -- Finally (q*q)/(q²-t²) - 1 = (t*t)/(q²-t²)
  have hone : (1 : F) = (q * q - t * t) / (q * q - t * t) := by
    rw [div_eq_mul_inv, mul_inv_cancel (q * q - t * t) hdenom_ne]
  rw [hone, div_eq_mul_inv (q * q), div_eq_mul_inv (q * q - t * t), ← sub_mul, ← div_eq_mul_inv]
  have hnum : q * q - (q * q - t * t) = t * t := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [hnum]

/-- **Sharp Quadratic Smoothing Loss Bound**:
    For `0 < q`, `0 ≤ δ` with `2 δ² ≤ q²`, and `-δ ≤ t ≤ δ`:
    both `q + t > 0` and `q - t > 0`, and
      `0 ≤ (q / (q + t) + q / (q - t)) / 2 - 1 ≤ (2 * δ²) / q²`. -/
theorem symm_smoothing_loss_bound {q δ t : F}
    (hq : 0 < q) (hδq : (1 + 1) * (δ * δ) ≤ q * q)
    (htlo : -δ ≤ t) (hthi : t ≤ δ) :
    0 ≤ (q / (q + t) + q / (q - t)) / (1 + 1) - 1 ∧
    (q / (q + t) + q / (q - t)) / (1 + 1) - 1 ≤ ((1 + 1) * (δ * δ)) / (q * q) := by
  have ht2 : t * t ≤ δ * δ := sq_le_sq_of_abs_le htlo hthi
  have h2_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have hq2_pos : 0 < q * q := mul_pos hq hq
  -- Show q² - t² ≥ q² / 2 > 0!
  have h2t2 : (1 + 1) * (t * t) ≤ q * q :=
    le_trans (mul_le_mul_of_nonneg_left ht2 (le_of_lt h2_pos)) hδq
  have h2t2_eq : (1 + 1) * (t * t) = t * t + t * t := by rw [right_distrib, one_mul]
  have hden_ge : q * q ≤ (1 + 1) * (q * q - t * t) := by
    rw [mul_sub, right_distrib, one_mul]
    apply le_of_sub_nonneg
    have hsub : q * q + q * q - (1 + 1) * (t * t) - q * q = q * q - (1 + 1) * (t * t) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
          add_comm (-((1 + 1) * (t * t))) (-(q * q)), ← add_assoc,
          add_assoc (q * q) (q * q) (-(q * q)), add_neg_cancel, add_zero]
    rw [hsub]
    exact sub_nonneg_of_le h2t2
  have hden_pos : 0 < q * q - t * t := by
    have hmul_pos : 0 < (1 + 1) * (q * q - t * t) := by
      rw [lt_iff_le_not_le]
      refine ⟨le_trans (le_of_lt hq2_pos) hden_ge, ?_⟩
      intro hle; exact not_le_of_lt hq2_pos (le_trans hden_ge hle)
    rcases le_total (q * q - t * t) 0 with hle | hge
    · exfalso
      have := mul_le_mul_of_nonneg_left hle (le_of_lt h2_pos)
      rw [mul_zero] at this
      exact not_le_of_lt hmul_pos this
    · rw [lt_iff_le_not_le]; refine ⟨hge, ?_⟩
      intro hle
      have h0 : q * q - t * t = 0 := le_antisymm hle hge
      rw [h0, mul_zero] at hmul_pos
      exact not_le_of_lt hmul_pos (le_refl 0)
  have hqp_ne : q + t ≠ 0 := by
    intro h0
    have hprod : (q + t) * (q - t) = 0 := by rw [h0, zero_mul]
    rw [mul_add_sub_sq] at hprod
    exact ne_of_gt hden_pos hprod
  have hqm_ne : q - t ≠ 0 := by
    intro h0
    have hprod : (q + t) * (q - t) = 0 := by rw [h0, mul_zero]
    rw [mul_add_sub_sq] at hprod
    exact ne_of_gt hden_pos hprod
  rw [symm_smoothing_loss_id hqp_ne hqm_ne]
  constructor
  · exact div_nonneg (sq_nonneg t) hden_pos
  · -- Need: (t*t) / (q² - t²) ≤ ((1+1)*(δ*δ)) / (q*q)
    -- Cross-multiply: (t*t) * (q*q) ≤ ((1+1)*(δ*δ)) * (q² - t²)
    rw [div_le_iff hden_pos]
    have hcross : (t * t) * (q * q) ≤ ((1 + 1) * (δ * δ)) * (q * q - t * t) := by
      have h1 := mul_le_mul_of_nonneg_right ht2 (le_of_lt hq2_pos)
      have h2 := mul_le_mul_of_nonneg_left hden_ge (sq_nonneg δ)
      have h3 := le_trans h1 h2
      rwa [← mul_assoc (δ * δ) (1 + 1), mul_comm (δ * δ) (1 + 1)] at h3
    have h1 := div_le_div_of_nonneg_right hcross hq2_pos
    rw [div_eq_mul_inv ((t * t) * (q * q)), mul_assoc, mul_inv_cancel (q * q) (ne_of_gt hq2_pos),
        mul_one] at h1
    rw [div_eq_mul_inv (((1 + 1) * (δ * δ)) * (q * q - t * t)),
        mul_comm ((1 + 1) * (δ * δ)) (q * q - t * t), mul_assoc,
        mul_comm (q * q - t * t), ← div_eq_mul_inv] at h1
    exact h1

/-- **Algebraic Pairing Lower Bound**:
    If `2 * (J + E) = I_real + I_spec` with `I_real ≥ 0` and `I_spec ≥ 0`, then `-E ≤ J`. -/
theorem pairing_identity_lower_bound {J E I_real I_spec : F}
    (hpair : (1 + 1) * (J + E) = I_real + I_spec)
    (hreal : 0 ≤ I_real) (hspec : 0 ≤ I_spec) :
    -E ≤ J := by
  have h2_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have hsum : 0 ≤ (1 + 1) * (J + E) := by rw [hpair]; exact add_nonneg hreal hspec
  have hdiv := div_nonneg hsum h2_pos
  rw [div_eq_mul_inv, mul_comm (1 + 1), mul_assoc, mul_inv_cancel (1 + 1) (ne_of_gt h2_pos),
      mul_one] at hdiv
  have hsub : 0 ≤ J - (-E) := by rwa [sub_eq_add_neg, neg_neg]
  exact le_of_sub_nonneg hsub

/-- **Master Strict Separation Theorem (Abstract)**:
    If:
      1. `-e_Jel ≤ C_MB` (many-body screening upper bound),
      2. `∀ f, Admissible f → C_obs ≤ J f` (universal two-point obstruction lower bound),
      3. `C_MB < C_obs` (strict separation gap),
    then for EVERY admissible radial positive-type screening function `f`:
      `-e_Jel < J f`  AND  `0 < C_obs - C_MB ≤ J f - (-e_Jel)`. -/
theorem strict_separation_theorem {α : Type v}
    (Admissible : α → Prop) (J : α → F)
    (neg_e_Jel C_MB C_obs : F)
    (h_upper : neg_e_Jel ≤ C_MB)
    (h_lower : ∀ f, Admissible f → C_obs ≤ J f)
    (h_gap : C_MB < C_obs) :
    (0 < C_obs - C_MB) ∧
    (∀ f, Admissible f → neg_e_Jel < J f ∧ C_obs - C_MB ≤ J f - neg_e_Jel) := by
  have hgap_pos : 0 < C_obs - C_MB := by
    rw [lt_iff_le_not_le]
    refine ⟨sub_nonneg_of_le (le_of_lt h_gap), ?_⟩
    intro hle
    have h0 : C_obs - C_MB = 0 := le_antisymm hle (sub_nonneg_of_le (le_of_lt h_gap))
    have heq : C_obs = C_MB := by
      have := congrArg (fun z => z + C_MB) h0
      dsimp only at this
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
      exact this
    exact ne_of_gt h_gap heq
  refine ⟨hgap_pos, fun f hf => ?_⟩
  have hJf := h_lower f hf
  have hmargin : C_obs - C_MB ≤ J f - neg_e_Jel := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have hneg : -C_MB ≤ -neg_e_Jel := by
      apply le_of_sub_nonneg
      rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
      exact sub_nonneg_of_le h_upper
    exact add_le_add hJf hneg
  have hstrict : neg_e_Jel < J f := by
    have hpos : 0 < J f - neg_e_Jel := by
      rw [lt_iff_le_not_le]
      refine ⟨le_trans (le_of_lt hgap_pos) hmargin, ?_⟩
      intro hle; exact not_le_of_lt hgap_pos (le_trans hmargin hle)
    rw [lt_iff_le_not_le]
    refine ⟨le_of_sub_nonneg (le_of_lt hpos), ?_⟩
    intro hle
    have h0 := sub_nonneg_of_le hle
    -- 0 ≤ neg_e_Jel - J f implies J f - neg_e_Jel ≤ 0
    have hneg : J f - neg_e_Jel ≤ 0 := by
      apply le_of_sub_nonneg
      rw [sub_eq_add_neg, zero_add, sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
      exact h0
    exact not_le_of_lt hpos hneg
  exact ⟨hstrict, hmargin⟩

end CoreTheorems

end SmoothingAndPairing
end Jellium
