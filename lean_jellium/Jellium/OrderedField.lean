/-
  Jellium.OrderedField
  ====================
  Minimal zero-dependency linearly ordered field interface so all analytic/algebraic
  lemmas (angular corners, sinc^4 smoothing, Jensen energy loss, Bernstein positivity,
  Bochner-Fubini pairing) hold simultaneously over ℝ and ℚ without external dependencies.
-/

namespace Jellium

class HasZero (α : Type u) where
  zero : α

class HasOne (α : Type u) where
  one : α

instance {α : Type u} [HasZero α] : OfNat α 0 := ⟨HasZero.zero⟩
instance {α : Type u} [HasOne α] : OfNat α 1 := ⟨HasOne.one⟩

/-- Minimal axioms of a linearly ordered commutative field (satisfied by ℝ and ℚ). -/
class OrdField (F : Type u) extends Add F, Sub F, Mul F, Div F, Neg F, HasZero F, HasOne F, LE F, LT F where
  add_comm : ∀ a b : F, a + b = b + a
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  zero_add : ∀ a : F, 0 + a = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_comm : ∀ a b : F, a * b = b * a
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * (1 / a) = 1
  div_eq_mul_inv : ∀ a b : F, a / b = a * (1 / b)
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : F}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : F, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_nonneg : ∀ {a b : F}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : F) < 1

namespace OrdField

variable {F : Type u} [OrdField F]

theorem add_zero (a : F) : a + 0 = a := by rw [add_comm, zero_add]
theorem mul_one (a : F) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add_cancel (a : F) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : F) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : F) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [add_neg_cancel, ← right_distrib, add_neg_cancel, zero_mul]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : F) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  exact Eq.symm <| calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := add_assoc _ _ _
    _ = a + ((b + (-b)) + (-a)) := by rw [add_comm (-a) (-b), ← add_assoc b (-b) (-a)]
    _ = a + (0 + (-a)) := by rw [add_neg_cancel]
    _ = a + (-a) := by rw [zero_add]
    _ = 0 := add_neg_cancel _

theorem neg_zero : -(0 : F) = 0 := by
  apply add_left_cancel (a := (0 : F))
  rw [add_neg_cancel, add_zero]

theorem sub_self (a : F) : a - a = 0 := by rw [sub_eq_add_neg, add_neg_cancel]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : F} (h : a < b) : ¬(b ≤ a) := ((lt_iff_le_not_le a b).mp h).2

theorem ne_of_gt {a b : F} (h : b < a) : a ≠ b := by
  intro heq; subst heq; exact not_le_of_lt h (le_refl a)

theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem sub_nonneg {a b : F} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_left h a
    rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1

theorem sub_nonneg_of_le {a b : F} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
theorem le_of_sub_nonneg {a b : F} (h : 0 ≤ b - a) : a ≤ b := sub_nonneg.mp h

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb; rwa [zero_add] at this

theorem zero_le_one : (0 : F) ≤ 1 := le_of_lt zero_lt_one

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [lt_iff_le_not_le]
  constructor
  · exact add_nonneg (le_of_lt ha) hb
  · intro hle
    have h1 := add_le_add_right hle (-b)
    rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h1
    have h2 : a ≤ 0 := le_trans h1 (by
      have := add_le_add_right hb (-b)
      rwa [zero_add, add_neg_cancel] at this)
    exact not_le_of_lt ha h2

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff_le_not_le]
  constructor
  · exact mul_nonneg (le_of_lt ha) (le_of_lt hb)
  · intro hle
    have h0 : a * b = 0 := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
    have ha0 : a ≠ 0 := ne_of_gt ha
    have h1 : (1 / a) * (a * b) = (1 / a) * 0 := congrArg (fun x => (1 / a) * x) h0
    rw [← mul_assoc, mul_comm (1 / a) a, mul_inv_cancel a ha0, one_mul, mul_zero] at h1
    exact ne_of_gt hb h1

theorem inv_pos {a : F} (ha : 0 < a) : 0 < 1 / a := by
  rcases le_total 0 (1 / a) with h | h
  · rw [lt_iff_le_not_le]; refine ⟨h, ?_⟩
    intro hle
    have h0 : 1 / a = 0 := le_antisymm hle h
    have h1 := mul_inv_cancel a (ne_of_gt ha)
    rw [h0, mul_zero] at h1
    exact not_le_of_lt (zero_lt_one (F := F)) (by rw [← h1]; exact le_refl 0)
  · exfalso
    have hneg : 0 ≤ -(1 / a) := by
      have := sub_nonneg_of_le h
      rwa [sub_eq_add_neg, zero_add] at this
    have hp := mul_nonneg (le_of_lt ha) hneg
    rw [mul_neg, mul_inv_cancel a (ne_of_gt ha)] at hp
    have h1 := add_le_add_left hp 1
    rw [add_zero, add_neg_cancel] at h1
    exact not_le_of_lt (zero_lt_one (F := F)) h1

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem div_le_div_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c]
  exact mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem le_div_iff {a b c : F} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_eq_mul_inv, mul_assoc, mul_comm (1 / c) c, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right h hc
    rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1

theorem div_le_iff {a b c : F} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_eq_mul_inv, mul_assoc, mul_comm (1 / c) c, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right h hc
    rw [div_eq_mul_inv (b * c) c, mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1
    exact h1

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := sub_nonneg_of_le h; rwa [sub_eq_add_neg, zero_add] at this
    have hp := mul_nonneg hn hn
    rwa [neg_mul, mul_neg, neg_neg] at hp

theorem add_add_add_comm (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem mul_mul_mul_comm (a b c d : F) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc]

/-- Pure algebraic helper: `(q - x)*p + (x - p)*q = (q - p)*x`. -/
theorem linear_interp_id (p q x : F) : (q - x) * p + (x - p) * q = (q - p) * x := by
  rw [sub_mul, sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [mul_comm q p, mul_comm x q, mul_comm x p]
  rw [add_add_add_comm (p * q) (-(p * x)) (q * x) (-(p * q))]
  rw [add_comm (-(p * x)) (-(p * q))]
  rw [add_add_add_comm (p * q) (q * x) (-(p * q)) (-(p * x))]
  rw [add_neg_cancel, zero_add]

/-- Pure algebraic helper: `(q - x)*(-p^2) + (x - p)*(-q^2) + (q - p)*(x - p)*(q - x) = (q - p)*(-x^2)`. -/
theorem quad_interp_id (p q x : F) :
    (q - x) * (-(p * p)) + (x - p) * (-(q * q)) + (q - p) * ((x - p) * (q - x)) =
    (q - p) * (-(x * x)) := by
  -- Check via: -(q-x)*p^2 - (x-p)*q^2 + (q-p)*((x-p)*(q-x) + x^2) = 0
  -- First show (x - p)*(q - x) + x*x = x*(p + q) - p*q:
  have hxq : (x - p) * (q - x) + x * x = (p + q) * x - p * q := by
    rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add, neg_neg, right_distrib]
    rw [mul_comm x q]
    -- ((q*x + -(x*x)) + (-(p*q) + p*x)) + x*x = (p*x + q*x) + -(p*q)
    calc ((q * x + -(x * x)) + (-(p * q) + p * x)) + x * x
        = ((q * x + p * x) + (-(x * x) + -(p * q))) + x * x := by
            rw [add_comm (-(p * q)) (p * x), add_add_add_comm]
      _ = (q * x + p * x) + ((-(p * q) + -(x * x)) + x * x) := by
            rw [add_assoc, add_comm (-(x * x)) (-(p * q))]
      _ = (q * x + p * x) + (-(p * q) + (-(x * x) + x * x)) := by rw [add_assoc (-(p * q))]
      _ = (p * x + q * x) + -(p * q) := by
            rw [neg_add_cancel, add_zero, add_comm (q * x) (p * x)]
  -- Also (q - x)*(p*p) + (x - p)*(q*q) = (q - p)*((p + q)*x - p*q)
  have hsq : (q - x) * (p * p) + (x - p) * (q * q) = (q - p) * ((p + q) * x - p * q) := by
    -- LHS = q*p^2 - x*p^2 + x*q^2 - p*q^2 = x*(q^2 - p^2) - p*q*(q - p) = (q - p)*(x*(q + p) - p*q)
    have hdiff : (q - p) * (p + q) = q * q - p * p := by
      rw [sub_mul, left_distrib, left_distrib, sub_eq_add_neg, neg_add, sub_eq_add_neg]
      rw [mul_comm p q]
      calc (q * p + q * q) + (-(p * p) + -(q * p))
          = (q * p + -(q * p)) + (q * q + -(p * p)) := by
              rw [add_comm (-(p * p)) (-(q * p)), add_add_add_comm]
        _ = q * q + -(p * p) := by rw [add_neg_cancel, zero_add]
    calc (q - x) * (p * p) + (x - p) * (q * q)
        = (q * (p * p) - x * (p * p)) + (x * (q * q) - p * (q * q)) := by rw [sub_mul, sub_mul]
      _ = x * (q * q - p * p) - (q - p) * (p * q) := by
            rw [mul_sub, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
            have h1 : q * (p * p) = p * (p * q) := by rw [mul_comm q (p * p), mul_assoc]
            have h2 : p * (q * q) = q * (p * q) := by rw [← mul_assoc, mul_comm (p * q) q]
            rw [h1, h2]
            calc (p * (p * q) + -(x * (p * p))) + (x * (q * q) + -(q * (p * q)))
                = (x * (q * q) + -(q * (p * q))) + (-(x * (p * p)) + p * (p * q)) := by
                    rw [add_comm (p * (p * q) + -(x * (p * p))), add_comm (p * (p * q))]
              _ = (x * (q * q) + -(x * (p * p))) + (-(q * (p * q)) + p * (p * q)) := by
                    rw [add_add_add_comm]
      _ = (q - p) * ((p + q) * x) - (q - p) * (p * q) := by
            rw [← hdiff, mul_comm x ((q - p) * (p + q)), mul_assoc]
      _ = (q - p) * ((p + q) * x - p * q) := by rw [← mul_sub]
  -- Combine hxq and hsq!
  have hneg_sq : (q - x) * (-(p * p)) + (x - p) * (-(q * q)) = -((q - p) * ((p + q) * x - p * q)) := by
    rw [mul_neg, mul_neg, ← neg_add, hsq]
  rw [hneg_sq]
  have h1 : (q - p) * ((x - p) * (q - x)) = (q - p) * ((p + q) * x - p * q) + (q - p) * (-(x * x)) := by
    rw [← left_distrib, ← hxq, add_assoc, add_neg_cancel, add_zero]
  rw [h1, ← add_assoc, neg_add_cancel, zero_add]

/-- Concave quadratic corner minimum: if `f(x) = -A x^2 + B x + C` with `A ≥ 0`,
    then on `[p, q]`, `f(x) ≥ min(f(p), f(q))`. Pure algebra, zero calculus! -/
theorem concave_quad_ge_corners {A B C p q x m : F}
    (hA : 0 ≤ A) (hp : p ≤ x) (hq : x ≤ q)
    (hfp : m ≤ -(A * (p * p)) + B * p + C)
    (hfq : m ≤ -(A * (q * q)) + B * q + C) :
    m ≤ -(A * (x * x)) + B * x + C := by
  by_cases heq : p = q
  · have hxp : x = p := le_antisymm (by rw [heq]; exact hq) hp
    rw [hxp]; exact hfp
  · have hlt : p < q := by
      rw [lt_iff_le_not_le]
      exact ⟨le_trans hp hq, fun hle => heq (le_antisymm (le_trans hp hq) hle)⟩
    have hqp_pos : 0 < q - p := by
      rw [lt_iff_le_not_le]; refine ⟨sub_nonneg_of_le (le_of_lt hlt), ?_⟩
      intro hle
      have hle2 := add_le_add_right hle p
      rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at hle2
      exact not_le_of_lt hlt hle2
    have h1 : 0 ≤ (q - x) * (-(A * (p * p)) + B * p + C - m) :=
      mul_nonneg (sub_nonneg_of_le hq) (sub_nonneg_of_le hfp)
    have h2 : 0 ≤ (x - p) * (-(A * (q * q)) + B * q + C - m) :=
      mul_nonneg (sub_nonneg_of_le hp) (sub_nonneg_of_le hfq)
    have h3 : 0 ≤ A * ((q - p) * ((x - p) * (q - x))) :=
      mul_nonneg hA (mul_nonneg (le_of_lt hqp_pos)
        (mul_nonneg (sub_nonneg_of_le hp) (sub_nonneg_of_le hq)))
    have hsum : 0 ≤ (q - x) * (-(A * (p * p)) + B * p + C - m)
                  + (x - p) * (-(A * (q * q)) + B * q + C - m)
                  + A * ((q - p) * ((x - p) * (q - x))) :=
      add_nonneg (add_nonneg h1 h2) h3
    have hid : (q - x) * (-(A * (p * p)) + B * p + C - m)
             + (x - p) * (-(A * (q * q)) + B * q + C - m)
             + A * ((q - p) * ((x - p) * (q - x)))
             = (q - p) * (-(A * (x * x)) + B * x + C - m) := by
      have hsub_assoc : ∀ u v w : F, u + v - w = u + (v - w) := fun u v w => by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      have hCm : (q - x) * (C - m) + (x - p) * (C - m) = (q - p) * (C - m) := by
        rw [← right_distrib]
        have : (q - x) + (x - p) = q - p := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-x) x (-p),
              neg_add_cancel, zero_add, ← sub_eq_add_neg]
        rw [this]
      have hB : (q - x) * (B * p) + (x - p) * (B * q) = (q - p) * (B * x) := by
        calc (q - x) * (B * p) + (x - p) * (B * q)
            = B * ((q - x) * p + (x - p) * q) := by
                rw [left_distrib, ← mul_assoc B (q - x) p, mul_comm B (q - x), mul_assoc (q - x) B p,
                    ← mul_assoc B (x - p) q, mul_comm B (x - p), mul_assoc (x - p) B q]
          _ = B * ((q - p) * x) := by rw [linear_interp_id]
          _ = (q - p) * (B * x) := by rw [← mul_assoc, mul_comm B (q - p), mul_assoc]
      have hA_part : (q - x) * (-(A * (p * p))) + (x - p) * (-(A * (q * q)))
                   + A * ((q - p) * ((x - p) * (q - x)))
                   = (q - p) * (-(A * (x * x))) := by
        have hm1 : (q - x) * (-(A * (p * p))) = A * ((q - x) * (-(p * p))) := by
          rw [mul_neg, mul_neg, mul_neg, ← mul_assoc, mul_comm (q - x) A, mul_assoc]
        have hm2 : (x - p) * (-(A * (q * q))) = A * ((x - p) * (-(q * q))) := by
          rw [mul_neg, mul_neg, mul_neg, ← mul_assoc, mul_comm (x - p) A, mul_assoc]
        have hm3 : (q - p) * (-(A * (x * x))) = A * ((q - p) * (-(x * x))) := by
          rw [mul_neg, mul_neg, mul_neg, ← mul_assoc, mul_comm (q - p) A, mul_assoc]
        rw [hm1, hm2, hm3, ← left_distrib, ← left_distrib, quad_interp_id]
      rw [hsub_assoc, hsub_assoc, hsub_assoc]
      rw [left_distrib (q - x), left_distrib (q - x), left_distrib (x - p), left_distrib (x - p)]
      rw [left_distrib (q - p), left_distrib (q - p)]
      let t1 := (q - x) * -(A * (p * p))
      let t2 := (q - x) * (B * p)
      let t3 := (q - x) * (C - m)
      let u1 := (x - p) * -(A * (q * q))
      let u2 := (x - p) * (B * q)
      let u3 := (x - p) * (C - m)
      let w  := A * ((q - p) * ((x - p) * (q - x)))
      have hrearr : ((t1 + t2) + t3) + ((u1 + u2) + u3) + w
                  = ((t1 + u1 + w) + (t2 + u2)) + (t3 + u3) := by
        calc ((t1 + t2) + t3) + ((u1 + u2) + u3) + w
            = (((t1 + t2) + (u1 + u2)) + (t3 + u3)) + w := by
                rw [add_add_add_comm (t1 + t2) t3 (u1 + u2) u3]
          _ = (((t1 + u1) + (t2 + u2)) + (t3 + u3)) + w := by
                rw [add_add_add_comm t1 t2 u1 u2]
          _ = ((t1 + u1) + (t2 + u2)) + ((t3 + u3) + w) := by
                rw [add_assoc]
          _ = ((t1 + u1) + (t2 + u2)) + (w + (t3 + u3)) := by
                rw [add_comm (t3 + u3) w]
          _ = (((t1 + u1) + (t2 + u2)) + w) + (t3 + u3) := by
                rw [← add_assoc]
          _ = ((t1 + u1) + ((t2 + u2) + w)) + (t3 + u3) := by
                rw [add_assoc (t1 + u1) (t2 + u2) w]
          _ = ((t1 + u1) + (w + (t2 + u2))) + (t3 + u3) := by
                rw [add_comm (t2 + u2) w]
          _ = (((t1 + u1) + w) + (t2 + u2)) + (t3 + u3) := by
                rw [← add_assoc (t1 + u1) w (t2 + u2)]
      change ((t1 + t2) + t3) + ((u1 + u2) + u3) + w = _
      rw [hrearr]
      change (((q - x) * -(A * (p * p)) + (x - p) * -(A * (q * q)) + A * ((q - p) * ((x - p) * (q - x))))
              + ((q - x) * (B * p) + (x - p) * (B * q)))
             + ((q - x) * (C - m) + (x - p) * (C - m)) = _
      rw [hA_part, hB, hCm]
    rw [hid] at hsum
    have hdiv := div_nonneg hsum hqp_pos
    rw [div_eq_mul_inv, mul_comm (q - p), mul_assoc, mul_inv_cancel (q - p) (ne_of_gt hqp_pos), mul_one] at hdiv
    exact le_of_sub_nonneg hdiv

end OrdField
end Jellium
