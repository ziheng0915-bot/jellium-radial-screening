/-
  Jellium.GuardedPeeling
  ======================
  Formal Lean 4 (v4.16.0, zero external dependencies, zero `sorry`) verification of:
    1. Lemma 4 (Angular corners): over any linearly ordered field F (hence ℝ and ℚ),
       for 0 < a < b with b² ≤ a² + a*b (i.e. b/a ≤ φ), d = b - a²/b, c = 1 - a²/(2b²):
       F(u, v) = (u² + v² - a²) / (2 u v) ≤ c for ALL (u, v) ∈ [d, b] × [a, b]
       (covering simultaneously both [a, b]² and the guard rectangle [d, a] × [a, b]).
    2. Exact Musin-Tarasov rational angular margin checks (N=13: q ≤ 1.04557272,
       N=14: q ≤ 1.07082131) proved inside the Lean 4 kernel by `decide`.
    3. Theorem 5 (Guarded layer peeling): for EVERY finite configuration (with
       multiplicities allowed), symmetric `short`, `deep`, `band` predicates,
       and spherical-code capacity k:
         2 * G_band(V) ≤ k * |V| + 2 * (k - 1) * S_short(V) + 2 * S_deep(V).
-/

import Jellium.OrderedField

namespace Jellium
namespace GuardedPeeling

open OrdField

/-! ### Part 1: Lemma 4 — Exact Angular Corners Bound over Any Ordered Field -/

section AngularCorners

variable {F : Type u} [OrdField F]

/-- Numerator of `2 b² u v * (c - F(u, v))` where `c = 1 - a²/(2 b²)` and `F(u,v) = (u²+v²-a²)/(2uv)`:
    `P(u, v) = (2 b² - a²) u v - b² (u² + v² - a²)`. -/
def cornerNum (a b u v : F) : F :=
  -((b * b) * (u * u)) + ((b * b + b * b - a * a) * v) * u + (b * b) * (a * a - v * v)

theorem cornerNum_eq (a b u v : F) :
    cornerNum a b u v = (b * b + b * b - a * a) * (u * v) - (b * b) * (u * u + v * v - a * a) := by
  unfold cornerNum
  rw [mul_sub (b * b) (u * u + v * v) (a * a), left_distrib (b * b) (u * u) (v * v),
      mul_sub (b * b) (a * a) (v * v),
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add, neg_add, neg_neg]
  have h2 : (b * b + b * b + -(a * a)) * (u * v) = (b * b + b * b + -(a * a)) * v * u := by
    rw [mul_comm u v, ← mul_assoc]
  rw [h2]
  rw [add_comm (-((b * b) * (u * u))) ((b * b + b * b + -(a * a)) * v * u)]
  rw [add_assoc ((b * b + b * b + -(a * a)) * v * u)]
  apply congrArg (fun z => (b * b + b * b + -(a * a)) * v * u + z)
  calc -((b * b) * (u * u)) + ((b * b) * (a * a) + -((b * b) * (v * v)))
      = -((b * b) * (u * u)) + (-((b * b) * (v * v)) + (b * b) * (a * a)) := by
          rw [add_comm ((b * b) * (a * a)) (-((b * b) * (v * v)))]
    _ = (-((b * b) * (u * u)) + -((b * b) * (v * v))) + (b * b) * (a * a) := by
          rw [← add_assoc]

theorem cornerNum_symm (a b u v : F) : cornerNum a b u v = cornerNum a b v u := by
  rw [cornerNum_eq, cornerNum_eq, mul_comm u v, add_comm (u * u) (v * v)]

/-- Helper algebraic identity used in both `(b, a)` and `(d, a)` corner bounds. -/
theorem ba_factor_id (a b : F) :
    (b - a) * (a * a + a * b - b * b) = (b * b + b * b - a * a) * a - b * (b * b) := by
  rw [sub_mul b a, mul_sub b, mul_sub a, left_distrib b, left_distrib a,
      sub_mul (b * b + b * b) (a * a) a, right_distrib (b * b) (b * b) a,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add, neg_add, neg_neg]
  have p1 : b * (a * a) = a * (a * b) := by rw [mul_comm b (a * a), mul_assoc]
  have p3 : b * (a * b) = b * b * a := by rw [← mul_assoc, mul_comm b a, mul_assoc, mul_comm a (b * b)]
  have p4 : a * (b * b) = b * b * a := by rw [mul_comm]
  have p5 : a * (a * a) = a * a * a := by rw [mul_assoc]
  rw [p1, p3, p4, p5]
  rw [add_comm (-(a * a * a)) (-(a * (a * b)))]
  calc ((a * (a * b) + b * b * a) + -(b * (b * b))) + ((-(a * (a * b)) + -(a * a * a)) + b * b * a)
      = ((a * (a * b) + -(a * (a * b))) + (b * b * a + -(a * a * a))) + (-(b * (b * b)) + b * b * a) := by
          rw [add_add_add_comm (a * (a * b) + b * b * a) (-(b * (b * b))) (-(a * (a * b)) + -(a * a * a)) (b * b * a)]
          rw [add_add_add_comm (a * (a * b)) (b * b * a) (-(a * (a * b))) (-(a * a * a))]
    _ = (b * b * a + -(a * a * a)) + (b * b * a + -(b * (b * b))) := by
          rw [add_neg_cancel, zero_add, add_comm (-(b * (b * b))) (b * b * a)]
    _ = ((b * b * a + b * b * a) + -(a * a * a)) + -(b * (b * b)) := by
          rw [add_add_add_comm, ← add_assoc]

/-- Corner (b, b): `cornerNum a b b b = 0`. -/
theorem cornerNum_bb (a b : F) : cornerNum a b b b = 0 := by
  rw [cornerNum_eq, mul_comm (b * b + b * b - a * a) (b * b), sub_self]

/-- Corner (b, a): `cornerNum a b b a = b * (b - a) * (a² + a*b - b²) ≥ 0` when `a ≤ b` and `b² ≤ a² + a*b`. -/
theorem cornerNum_ba_nonneg {a b : F} (ha : 0 < a) (hab : a ≤ b) (hphi : b * b ≤ a * a + a * b) :
    0 ≤ cornerNum a b b a := by
  have hb : 0 ≤ b := le_trans (le_of_lt ha) hab
  have hid : cornerNum a b b a = b * ((b - a) * (a * a + a * b - b * b)) := by
    rw [cornerNum_eq]
    have hsimp : b * b + a * a - a * a = b * b := by
      rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    rw [hsimp]
    calc (b * b + b * b - a * a) * (b * a) - b * b * (b * b)
        = b * ((b * b + b * b - a * a) * a) - b * (b * (b * b)) := by
            rw [← mul_assoc (b * b + b * b - a * a) b a, mul_comm (b * b + b * b - a * a) b,
                mul_assoc, mul_assoc b b (b * b)]
      _ = b * ((b * b + b * b - a * a) * a - b * (b * b)) := by rw [← mul_sub]
      _ = b * ((b - a) * (a * a + a * b - b * b)) := by rw [← ba_factor_id]
  rw [hid]
  exact mul_nonneg hb (mul_nonneg (sub_nonneg_of_le hab) (sub_nonneg_of_le hphi))

/-- Corner (d, b) where `d = b - a²/b`: `cornerNum a b d b = 0` identically! -/
theorem cornerNum_db {a b : F} (hb : b ≠ 0) :
    cornerNum a b (b - a * a / b) b = 0 := by
  let d := b - a * a / b
  change cornerNum a b d b = 0
  have hbd : b * d = b * b - a * a := by
    dsimp [d]; rw [mul_sub, div_eq_mul_inv, mul_comm (a * a) (1 / b), ← mul_assoc,
                   mul_inv_cancel b hb, one_mul]
  rw [cornerNum_eq]
  have hd2 : b * b * (d * d) = (b * d) * (b * d) := by rw [mul_mul_mul_comm]
  have hrhs : b * b * (d * d + b * b - a * a) = (b * b + b * b - a * a) * (d * b) := by
    have h1 : d * d + b * b - a * a = d * d + (b * b - a * a) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    rw [h1, left_distrib, hd2, ← hbd, ← right_distrib (b * d) (b * b) (b * d), hbd, mul_comm d b]
    have h2 : (b * b - a * a) + b * b = b * b + b * b - a * a := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(a * a)) (b * b), ← add_assoc]
    rw [h2, ← hbd]
  rw [hrhs, sub_self]

/-- Corner (d, a) where `d = b - a²/b`: `cornerNum a b d a ≥ 0` when `0 < a ≤ b` and `b² ≤ a² + a*b`. -/
theorem cornerNum_da_nonneg {a b : F} (ha : 0 < a) (hab : a ≤ b) (hphi : b * b ≤ a * a + a * b) :
    0 ≤ cornerNum a b (b - a * a / b) a := by
  have hb_pos : 0 < b := by
    rw [lt_iff_le_not_le]; refine ⟨le_trans (le_of_lt ha) hab, ?_⟩
    intro hle; exact not_le_of_lt ha (le_trans hab hle)
  have hb : b ≠ 0 := ne_of_gt hb_pos
  let d := b - a * a / b
  change 0 ≤ cornerNum a b d a
  have hbd : b * d = b * b - a * a := by
    dsimp [d]; rw [mul_sub, div_eq_mul_inv, mul_comm (a * a) (1 / b), ← mul_assoc,
                   mul_inv_cancel b hb, one_mul]
  have hd_nonneg : 0 ≤ d := by
    have h1 : 0 ≤ b * b - a * a := sub_nonneg_of_le (le_trans (mul_le_mul_of_nonneg_right hab (le_of_lt ha)) (mul_le_mul_of_nonneg_left hab (le_of_lt hb_pos)))
    rw [← hbd] at h1
    have h2 := div_nonneg h1 hb_pos
    rwa [div_eq_mul_inv, mul_comm b d, mul_assoc, mul_inv_cancel b hb, mul_one] at h2
  have hid : cornerNum a b d a = d * ((b - a) * (a * a + a * b - b * b) + a * a * b) := by
    rw [cornerNum_eq]
    have hsimp : d * d + a * a - a * a = d * d := by
      rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    rw [hsimp]
    have h1 : (b * b + b * b - a * a) * (d * a) - b * b * (d * d)
            = d * ((b * b + b * b - a * a) * a - b * (b * d)) := by
      rw [mul_sub d ((b * b + b * b - a * a) * a) (b * (b * d))]
      congr 1
      · rw [← mul_assoc, mul_comm (b * b + b * b - a * a) d, mul_assoc]
      · calc b * b * (d * d) = (b * d) * (b * d) := by rw [mul_mul_mul_comm]
          _ = (d * b) * (b * d) := by rw [mul_comm b d]
          _ = d * (b * (b * d)) := by rw [mul_assoc]
    rw [h1, hbd]
    apply congrArg (fun z => d * z)
    rw [ba_factor_id, mul_sub b (b * b) (a * a), sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, mul_comm b (a * a)]
  rw [hid]
  exact mul_nonneg hd_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg_of_le hab) (sub_nonneg_of_le hphi))
    (mul_nonneg (sq_nonneg a) (le_of_lt hb_pos)))

/-- **Lemma 4 (Angular Corners — Full Rectangle `[d, b] × [a, b]`)**:
    Over ANY linearly ordered field `F` (including ℝ and ℚ), for `0 < a ≤ b` with `b² ≤ a² + a*b`
    (`b/a ≤ φ`), `d = b - a²/b`, and EVERY `u ∈ [d, b]`, `v ∈ [a, b]` with `0 < u`:
      `(u² + v² - a²) / (2 u v) ≤ 1 - a² / (2 b²)`.
    This simultaneously proves BOTH the ordinary band `[a, b]²` AND the guard rectangle `[d, a] × [a, b]`! -/
theorem angular_corners_bound {a b u v : F}
    (ha : 0 < a) (hab : a ≤ b) (hphi : b * b ≤ a * a + a * b)
    (hu_pos : 0 < u) (hu_lo : b - a * a / b ≤ u) (hu_hi : u ≤ b)
    (hv_lo : a ≤ v) (hv_hi : v ≤ b) :
    (u * u + v * v - a * a) / ((1 + 1) * (u * v)) ≤ 1 - (a * a) / ((1 + 1) * (b * b)) := by
  have hb_pos : 0 < b := by
    rw [lt_iff_le_not_le]; refine ⟨le_trans (le_of_lt ha) hab, ?_⟩
    intro hle; exact not_le_of_lt ha (le_trans hab hle)
  have hb : b ≠ 0 := ne_of_gt hb_pos
  have hv_pos : 0 < v := by
    rw [lt_iff_le_not_le]; refine ⟨le_trans (le_of_lt ha) hv_lo, ?_⟩
    intro hle; exact not_le_of_lt ha (le_trans hv_lo hle)
  -- Step 1: Prove cornerNum a b u v ≥ 0 on [d, b] × [a, b] by 2 applications of concave_quad_ge_corners!
  have hnum : 0 ≤ cornerNum a b u v := by
    -- Fix v ∈ [a, b]: cornerNum a b u v is concave quadratic in u on [d, b]
    have hdv : 0 ≤ cornerNum a b (b - a * a / b) v := by
      rw [cornerNum_symm]
      exact concave_quad_ge_corners (sq_nonneg b) hv_lo hv_hi
        (by change 0 ≤ cornerNum a b a (b - a * a / b); rw [cornerNum_symm]; exact cornerNum_da_nonneg ha hab hphi)
        (by change 0 ≤ cornerNum a b b (b - a * a / b); rw [cornerNum_symm, cornerNum_db hb]; exact le_refl 0)
    have hbv : 0 ≤ cornerNum a b b v := by
      rw [cornerNum_symm]
      exact concave_quad_ge_corners (sq_nonneg b) hv_lo hv_hi
        (by change 0 ≤ cornerNum a b a b; rw [cornerNum_symm]; exact cornerNum_ba_nonneg ha hab hphi)
        (by change 0 ≤ cornerNum a b b b; rw [cornerNum_symm, cornerNum_bb]; exact le_refl 0)
    exact concave_quad_ge_corners (sq_nonneg b) hu_lo hu_hi hdv hbv
  -- Step 2: Divide `cornerNum ≥ 0` by `2 * b² * (u * v) > 0`!
  have h2_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have h2b2_pos : 0 < (1 + 1) * (b * b) := mul_pos h2_pos (mul_pos hb_pos hb_pos)
  have h2uv_pos : 0 < (1 + 1) * (u * v) := mul_pos h2_pos (mul_pos hu_pos hv_pos)
  rw [div_le_iff h2uv_pos]
  -- Goal: u² + v² - a² ≤ (1 - a²/(2b²)) * (2uv)
  -- Multiply both sides by 2b² > 0:
  have hle : (b * b) * (u * u + v * v - a * a) ≤ (b * b + b * b - a * a) * (u * v) := by
    rw [cornerNum_eq] at hnum
    exact le_of_sub_nonneg hnum
  have hle2 := mul_le_mul_of_nonneg_left hle (le_of_lt h2_pos)
  -- Rewrite LHS = (u² + v² - a²) * (2b²) and RHS = (1 - a²/(2b²)) * (2uv) * (2b²)
  have hgoal_mul : (u * u + v * v - a * a) * ((1 + 1) * (b * b))
                 ≤ (1 - a * a / ((1 + 1) * (b * b))) * ((1 + 1) * (u * v)) * ((1 + 1) * (b * b)) := by
    have hL : (u * u + v * v - a * a) * ((1 + 1) * (b * b))
            = (1 + 1) * ((b * b) * (u * u + v * v - a * a)) := by
      rw [mul_comm (u * u + v * v - a * a), mul_assoc]
    have hR : (1 - a * a / ((1 + 1) * (b * b))) * ((1 + 1) * (u * v)) * ((1 + 1) * (b * b))
            = (1 + 1) * ((b * b + b * b - a * a) * (u * v)) := by
      rw [mul_assoc, mul_comm ((1 + 1) * (u * v)) ((1 + 1) * (b * b)), ← mul_assoc,
          sub_mul, one_mul, div_eq_mul_inv, mul_assoc,
          mul_comm (1 / ((1 + 1) * (b * b))), mul_inv_cancel _ (ne_of_gt h2b2_pos), mul_one,
          right_distrib, one_mul]
      rw [← mul_assoc, mul_comm (b * b + b * b - a * a) (1 + 1), mul_assoc]
    rw [hL, hR]; exact hle2
  have hdiv := div_le_div_of_nonneg_right hgoal_mul h2b2_pos
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel _ (ne_of_gt h2b2_pos), mul_one,
      div_eq_mul_inv, mul_assoc, mul_inv_cancel _ (ne_of_gt h2b2_pos), mul_one] at hdiv
  exact hdiv

end AngularCorners

/-! ### Part 2: Exact Musin–Tarasov Rational Angular Thresholds (`decide`) -/

/-- Exact integer cross-multiplied verification for `k = 12` (Musin–Tarasov 2012,
    N=13 Tammes cosine ≥ `542636486829 / 10^12`):
    for `q = p / D = 104557272 / 10^8`,
    `1 - 1/(2 q²) < C / M`  iff  `M * (2 p² - D²) < C * (2 p²)`,
    AND `q² ≤ 1 + q`  iff  `p² ≤ D² + p * D` (`q ≤ φ`). -/
theorem tammes13_threshold_valid :
    let p : Nat := 104557272
    let D : Nat := 100000000
    let C : Nat := 542636486829
    let M : Nat := 1000000000000
    M * (2 * p * p - D * D) < C * (2 * p * p) ∧ p * p ≤ D * D + p * D := by
  decide

/-- Exact integer cross-multiplied verification for `k = 13` (Musin–Tarasov 2015,
    N=14 Tammes cosine ≥ `563950300360 / 10^12`):
    for `q = p / D = 107082131 / 10^8`,
    `1 - 1/(2 q²) < C / M`  iff  `M * (2 p² - D²) < C * (2 p²)`,
    AND `q² ≤ 1 + q`  iff  `p² ≤ D² + p * D` (`q ≤ φ`). -/
theorem tammes14_threshold_valid :
    let p : Nat := 107082131
    let D : Nat := 100000000
    let C : Nat := 563950300360
    let M : Nat := 1000000000000
    M * (2 * p * p - D * D) < C * (2 * p * p) ∧ p * p ≤ D * D + p * D := by
  decide

/-! ### Part 3: Theorem 5 — Sharp Guarded Layer-Peeling Combinatorial Theorem -/

section CombinatorialPeeling

variable {α : Type}

/-- Count ordered pairs `(x, y)` with `x ∈ xs`, `y ∈ ys` satisfying `R x y`. -/
def countCross (R : α → α → Bool) (xs ys : List α) : Nat :=
  xs.foldl (fun acc x => acc + (ys.filter (R x)).length) 0

/-- Count ordered off-diagonal pairs `(x, y)` inside `xs` (treating indices as distinct via list positions,
    so multiplicities are handled naturally!). -/
def countPairs2 (R : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (xs.filter (R x)).length + (xs.filter (fun y => R y x)).length + countPairs2 R xs

theorem foldl_add_shift (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem countCross_nil_left (R : α → α → Bool) (ys : List α) : countCross R [] ys = 0 := rfl

theorem countCross_cons_left (R : α → α → Bool) (x : α) (xs ys : List α) :
    countCross R (x :: xs) ys = (ys.filter (R x)).length + countCross R xs ys := by
  unfold countCross
  simp only [List.foldl]
  rw [foldl_add_shift]
  omega

theorem countCross_append_right (R : α → α → Bool) (xs ys zs : List α) :
    countCross R xs (ys ++ zs) = countCross R xs ys + countCross R xs zs := by
  induction xs with
  | nil => simp [countCross_nil_left]
  | cons a t ih =>
    rw [countCross_cons_left, countCross_cons_left, countCross_cons_left, ih,
        List.filter_append, List.length_append]
    omega

theorem countCross_append_left (R : α → α → Bool) (xs ys zs : List α) :
    countCross R (xs ++ ys) zs = countCross R xs zs + countCross R ys zs := by
  induction xs with
  | nil => simp [countCross_nil_left]
  | cons a t ih =>
    rw [List.cons_append, countCross_cons_left, countCross_cons_left, ih]
    omega

theorem countCross_symm {R : α → α → Bool} (hsym : ∀ x y, R x y = R y x) (xs ys : List α) :
    countCross R xs ys = countCross R ys xs := by
  induction xs generalizing ys with
  | nil =>
    rw [countCross_nil_left]
    induction ys with
    | nil => rfl
    | cons y t ih => rw [countCross_cons_left, List.filter_nil, List.length_nil, Nat.zero_add, ih]
  | cons x t ih =>
    rw [countCross_cons_left, ih]
    induction ys with
    | nil => simp [countCross_nil_left]
    | cons y ys ihy =>
      rw [countCross_cons_left, countCross_cons_left]
      simp only [List.filter_cons, hsym x y]
      cases R y x <;> simp [List.length_cons] <;> omega

/-- Greedy construction of an inclusion-maximal `short`-independent layer `(I, rest)` from `V`.
    Every `x ∈ I` has no `short`-neighbor in `I`, and every `v ∈ rest` has at least one `short`-neighbor in `I`. -/
def peelLayer (short : α → α → Bool) : List α → List α → List α → List α × List α
  | [], I, rest => (I, rest)
  | x :: xs, I, rest =>
    if I.any (fun y => short x y) then
      peelLayer short xs I (x :: rest)
    else
      peelLayer short xs (x :: I) rest

/-- Fundamental partition identity for `countPairs2`: for ANY symmetric `R` and any
    partition of `V` into two lists `A` and `B` built element-by-element from `V`,
    `countPairs2 R V = countPairs2 R A + countPairs2 R B + 2 * countCross R B A`. -/
theorem countPairs2_peel {R : α → α → Bool} (hsym : ∀ x y, R x y = R y x)
    (short : α → α → Bool) (xs I rest : List α) :
    countPairs2 R (xs ++ I ++ rest) =
      countPairs2 R (peelLayer short xs I rest).1 +
      countPairs2 R (peelLayer short xs I rest).2 +
      2 * countCross R (peelLayer short xs I rest).2 (peelLayer short xs I rest).1 := by
  -- Helper: countPairs2 R (A ++ B) = countPairs2 R A + countPairs2 R B + 2 * countCross R B A
  have happ : ∀ A B : List α, countPairs2 R (A ++ B) = countPairs2 R A + countPairs2 R B + 2 * countCross R B A := by
    intro A B
    induction A with
    | nil =>
      simp only [List.nil_append, countPairs2]
      have h0 : countCross R B [] = 0 := by
        rw [countCross_symm hsym, countCross_nil_left]
      omega
    | cons a t ih =>
      simp only [List.cons_append, countPairs2]
      rw [ih, List.filter_append, List.filter_append, List.length_append, List.length_append]
      have hsym_f : ∀ l : List α, (l.filter (fun y => R y a)).length = (l.filter (R a)).length := by
        intro l
        have hfn : (fun y => R y a) = R a := funext (fun y => hsym y a)
        rw [hfn]
      rw [hsym_f t, hsym_f B]
      have hcross : countCross R B (a :: t) = (B.filter (R a)).length + countCross R B t := by
        rw [countCross_symm hsym, countCross_cons_left, countCross_symm hsym]
      rw [hcross]
      omega
  induction xs generalizing I rest with
  | nil =>
    simp only [List.nil_append, peelLayer]
    exact happ I rest
  | cons x xs ih =>
    simp only [peelLayer]
    have hperm : countPairs2 R ((x :: xs) ++ I ++ rest) = countPairs2 R (xs ++ (x :: I) ++ rest) ∧
                 countPairs2 R ((x :: xs) ++ I ++ rest) = countPairs2 R (xs ++ I ++ (x :: rest)) := by
      -- Both sides equal countPairs2 R [x] + ... = 2*(xs+I+rest).filter(R x) + countPairs2 R (xs ++ I ++ rest)
      have hcons_mid : ∀ A B : List α, countPairs2 R (A ++ x :: B) =
          2 * ((A ++ B).filter (R x)).length + countPairs2 R (A ++ B) := by
        intro A B
        rw [happ A (x :: B), happ A B]
        simp only [countPairs2]
        have hsym_f : (B.filter (fun y => R y x)).length = (B.filter (R x)).length := by
          have hfn : (fun y => R y x) = R x := funext (fun y => hsym y x)
          rw [hfn]
        rw [hsym_f]
        have hcr : countCross R (x :: B) A = (A.filter (R x)).length + countCross R B A :=
          countCross_cons_left R x B A
        rw [hcr, List.filter_append, List.length_append]
        omega
      constructor
      · have h1 := hcons_mid [] (xs ++ I ++ rest)
        have h2 := hcons_mid xs (I ++ rest)
        simp only [List.nil_append, List.cons_append, List.append_assoc] at h1 h2 ⊢
        rw [h1, h2]
      · have h1 := hcons_mid [] (xs ++ I ++ rest)
        have h2 := hcons_mid (xs ++ I) rest
        simp only [List.nil_append, List.cons_append, List.append_assoc] at h1 h2 ⊢
        rw [h1, h2]
    split
    · rw [hperm.2]; exact ih I (x :: rest)
    · rw [hperm.1]; exact ih (x :: I) rest

/-- Length conservation of `peelLayer`. -/
theorem peelLayer_length (short : α → α → Bool) (xs I rest : List α) :
    (peelLayer short xs I rest).1.length + (peelLayer short xs I rest).2.length =
      xs.length + I.length + rest.length := by
  induction xs generalizing I rest with
  | nil => simp [peelLayer]
  | cons x xs ih =>
    simp only [peelLayer]
    split
    · rw [ih]; simp; omega
    · rw [ih]; simp; omega

/-- If `xs` is nonempty and `I = []`, the peeled layer `I'` is nonempty, so `rest'` is strictly shorter! -/
theorem peelLayer_rest_lt (short : α → α → Bool) (x : α) (xs : List α) :
    (peelLayer short (x :: xs) [] []).2.length < (x :: xs).length := by
  have h1 : peelLayer short (x :: xs) [] [] = peelLayer short xs [x] [] := by
    simp [peelLayer]
  rw [h1]
  have hlen := peelLayer_length short xs [x] []
  have hI : ∀ ys A B, 1 ≤ A.length → 1 ≤ (peelLayer short ys A B).1.length := by
    intro ys
    induction ys with
    | nil => intro A B hA; exact hA
    | cons y yt ih =>
      intro A B hA
      simp only [peelLayer]
      split
      · exact ih A (y :: B) hA
      · exact ih (y :: A) B (by simp)
  have hpos := hI xs [x] [] (by simp)
  simp only [List.length_cons, List.length_nil] at hlen ⊢
  omega

/-- Every vertex placed into `I'` is pairwise `short`-separated, and every vertex placed into `rest'`
    has at least one `short`-neighbor in `I'`. -/
def PairwiseNonShort (short : α → α → Bool) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, short x y = false) ∧ PairwiseNonShort short xs

theorem peelLayer_spec (short : α → α → Bool)
    (xs I rest : List α)
    (hI : PairwiseNonShort short I)
    (hR : ∀ v ∈ rest, ∃ y ∈ I, short v y = true) :
    PairwiseNonShort short (peelLayer short xs I rest).1 ∧
    (∀ v ∈ (peelLayer short xs I rest).2, ∃ y ∈ (peelLayer short xs I rest).1, short v y = true) := by
  induction xs generalizing I rest with
  | nil => exact ⟨hI, hR⟩
  | cons x xs ih =>
    simp only [peelLayer]
    split
    · rename_i hany
      apply ih I (x :: rest) hI
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · have ⟨y, hy, hxy⟩ := List.any_eq_true.mp hany
        exact ⟨y, hy, hxy⟩
      · exact hR v hv'
    · rename_i hany
      have hnone : ∀ y ∈ I, short x y = false := by
        intro y hy
        cases h : short x y
        · rfl
        · exfalso; apply hany; exact List.any_eq_true.mpr ⟨y, hy, h⟩
      apply ih (x :: I) rest ⟨hnone, hI⟩
      intro v hv
      have ⟨y, hy, hvy⟩ := hR v hv
      exact ⟨y, List.mem_cons_of_mem x hy, hvy⟩

/-- Internal edges of a `short`-separated layer `I`: if every `x ∈ I` has `≤ k` band-neighbors
    among the remaining elements of `I`, then `countPairs2 band I ≤ k * I.length`. -/
theorem internal_layer_bound {band short : α → α → Bool} {k : Nat}
    (hsym_b : ∀ x y, band x y = band y x)
    (hcap : ∀ I : List α, PairwiseNonShort short I → ∀ x ∈ I, (I.filter (band x)).length ≤ k)
    (I : List α) (hI : PairwiseNonShort short I) :
    countPairs2 band I ≤ k * I.length := by
  -- Note: countPairs2 band I ≤ countCross band I I = sum_{x ∈ I} (I.filter (band x)).length ≤ k * I.length!
  have hle : ∀ L : List α, countPairs2 band L ≤ countCross band L L := by
    intro L
    induction L with
    | nil => simp [countPairs2, countCross_nil_left]
    | cons a t ih =>
      simp only [countPairs2]
      rw [countCross_cons_left]
      have hsym_f : (t.filter (fun y => band y a)).length = (t.filter (band a)).length := by
        have hfn : (fun y => band y a) = band a := funext (fun y => hsym_b y a)
        rw [hfn]
      rw [hsym_f]
      have htail : countCross band t (a :: t) = (t.filter (band a)).length + countCross band t t := by
        rw [countCross_symm hsym_b, countCross_cons_left, countCross_symm hsym_b]
      rw [htail]
      simp only [List.filter_cons]
      cases band a a <;> simp [List.length_cons] <;> omega
  have hsum : ∀ xs : List α, (∀ x ∈ xs, (I.filter (band x)).length ≤ k) →
      countCross band xs I ≤ k * xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp [countCross_nil_left]
    | cons a t ih =>
      rw [countCross_cons_left]
      have ha := hxs a (List.mem_cons_self a t)
      have ht := ih (fun x hx => hxs x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  exact Nat.le_trans (hle I) (hsum I (hcap I hI))

/-- Cross-edge charging lemma for one layer `I` against `rest`:
    For every `v ∈ rest`, since `∃ y ∈ I, short v y`:
    - If `∃ g ∈ I, short v g ∧ ¬deep v g` (a guard in `[d, a)`), then `(I.filter (band v)).length ≤ k - 1`,
      charged to `(I.filter (short v)).length ≥ 1`!
    - Otherwise every `short`-neighbor of `v` in `I` is `deep`, so `(I.filter (deep v)).length ≥ 1`
      AND `(I.filter (band v)).length ≤ k`, charged to `(k - 1)*short + 1*deep`! -/
theorem cross_layer_bound {short deep band : α → α → Bool} {k : Nat}
    (hcap_ord : ∀ I : List α, PairwiseNonShort short I → ∀ v : α, (I.filter (band v)).length ≤ k)
    (hcap_guard : ∀ I : List α, PairwiseNonShort short I → ∀ v : α,
        (∃ g ∈ I, short v g = true ∧ deep v g = false) →
        (I.filter (band v)).length ≤ k - 1)
    (I rest : List α) (hI : PairwiseNonShort short I)
    (hR : ∀ v ∈ rest, ∃ y ∈ I, short v y = true) :
    countCross band rest I ≤ (k - 1) * countCross short rest I + countCross deep rest I := by
  induction rest with
  | nil => simp [countCross_nil_left]
  | cons v t ih =>
    rw [countCross_cons_left, countCross_cons_left, countCross_cons_left, Nat.mul_add]
    have ht := ih (fun w hw => hR w (List.mem_cons_of_mem v hw))
    have ⟨y0, hy0, hvy0⟩ := hR v (List.mem_cons_self v t)
    have hshort_pos : 1 ≤ (I.filter (short v)).length := by
      have hmem : y0 ∈ I.filter (short v) := List.mem_filter.mpr ⟨hy0, hvy0⟩
      cases hf : I.filter (short v) with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => simp
    by_cases hguard : ∃ g ∈ I, short v g = true ∧ deep v g = false
    · have hbv := hcap_guard I hI v hguard
      have h1 : k - 1 ≤ (k - 1) * (I.filter (short v)).length := by
        simpa using Nat.mul_le_mul_left (k - 1) hshort_pos
      omega
    · have hdeep0 : deep v y0 = true := by
        cases hd : deep v y0
        · exfalso; exact hguard ⟨y0, hy0, hvy0, hd⟩
        · rfl
      have hdeep_pos : 1 ≤ (I.filter (deep v)).length := by
        have hmem : y0 ∈ I.filter (deep v) := List.mem_filter.mpr ⟨hy0, hdeep0⟩
        cases hf : I.filter (deep v) with
        | nil => rw [hf] at hmem; cases hmem
        | cons _ _ => simp
      have hbv := hcap_ord I hI v
      have h1 : k - 1 ≤ (k - 1) * (I.filter (short v)).length := by
        simpa using Nat.mul_le_mul_left (k - 1) hshort_pos
      omega

/-- **Theorem 5 (Sharp Guarded Layer-Peeling Theorem — Zero `sorry`)**:
    For ANY finite particle configuration `V : List α` (multiplicities allowed), symmetric
    relations `short`, `deep`, `band`, and spherical-code capacity `k`:
      `countPairs2 band V ≤ k * V.length + (k - 1) * countPairs2 short V + countPairs2 deep V`.
    (Dividing by 2 for unordered pairs gives the paper's exact inequality:
      `G(a, b) ≤ (k/2) * N + (k - 1) * S(a) + S(d)`!) -/
theorem guarded_layer_peeling {short deep band : α → α → Bool} {k : Nat}
    (hsym_s : ∀ x y, short x y = short y x)
    (hsym_d : ∀ x y, deep x y = deep y x)
    (hsym_b : ∀ x y, band x y = band y x)
    (hcap_ord : ∀ I : List α, PairwiseNonShort short I → ∀ v : α, (I.filter (band v)).length ≤ k)
    (hcap_guard : ∀ I : List α, PairwiseNonShort short I → ∀ v : α,
        (∃ g ∈ I, short v g = true ∧ deep v g = false) →
        (I.filter (band v)).length ≤ k - 1)
    (V : List α) :
    countPairs2 band V ≤ k * V.length + (k - 1) * countPairs2 short V + countPairs2 deep V := by
  -- Strong induction on V.length
  suffices h : ∀ n (L : List α), L.length ≤ n →
      countPairs2 band L ≤ k * L.length + (k - 1) * countPairs2 short L + countPairs2 deep L from
    h V.length V (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro L hL
    cases L with
    | nil => simp [countPairs2]
    | cons _ _ => simp at hL
  | succ n ih =>
    intro L hL
    cases L with
    | nil => simp [countPairs2]
    | cons x xs =>
      let res := peelLayer short (x :: xs) [] []
      let I := res.1
      let rest := res.2
      have hlen : I.length + rest.length = (x :: xs).length := by
        have := peelLayer_length short (x :: xs) [] []
        simpa [I, rest, res] using this
      have hlt : rest.length ≤ n := by
        have hlt' : rest.length < (x :: xs).length := peelLayer_rest_lt short x xs
        simp only [List.length_cons] at hL hlt'
        omega
      have hspec := peelLayer_spec short (x :: xs) [] [] trivial (fun _ h => by cases h)
      have hI_sep : PairwiseNonShort short I := hspec.1
      have hR_cov : ∀ v ∈ rest, ∃ y ∈ I, short v y = true := hspec.2
      have hpb := countPairs2_peel hsym_b short (x :: xs) [] []
      have hps := countPairs2_peel hsym_s short (x :: xs) [] []
      have hpd := countPairs2_peel hsym_d short (x :: xs) [] []
      simp only [List.append_nil] at hpb hps hpd
      have hint : countPairs2 band I ≤ k * I.length :=
        internal_layer_bound hsym_b (fun J hJ v _ => hcap_ord J hJ v) I hI_sep
      have hcross : countCross band rest I ≤ (k - 1) * countCross short rest I + countCross deep rest I :=
        cross_layer_bound hcap_ord hcap_guard I rest hI_sep hR_cov
      have hrec := ih rest hlt
      -- Combine:
      -- countPairs2 band (x::xs) = countPairs2 band I + countPairs2 band rest + 2 * countCross band rest I
      -- ≤ k*|I| + (k*|rest| + (k-1)*short(rest) + deep(rest)) + 2*((k-1)*cross_short + cross_deep)
      -- ≤ k*(|I|+|rest|) + (k-1)*(short(I)+short(rest)+2*cross_short) + (deep(I)+deep(rest)+2*cross_deep)
      -- = k*|x::xs| + (k-1)*short(x::xs) + deep(x::xs) !
      change countPairs2 band (x :: xs) = countPairs2 band I + countPairs2 band rest + 2 * countCross band rest I at hpb
      change countPairs2 short (x :: xs) = countPairs2 short I + countPairs2 short rest + 2 * countCross short rest I at hps
      change countPairs2 deep (x :: xs) = countPairs2 deep I + countPairs2 deep rest + 2 * countCross deep rest I at hpd
      have hmul_len : k * I.length + k * rest.length = k * (x :: xs).length := by
        rw [← Nat.mul_add, hlen]
      have hmul_s : (k - 1) * countPairs2 short rest + 2 * ((k - 1) * countCross short rest I)
                  ≤ (k - 1) * countPairs2 short (x :: xs) := by
        rw [hps, Nat.mul_add, Nat.mul_add]
        have hcomm : 2 * ((k - 1) * countCross short rest I) = (k - 1) * (2 * countCross short rest I) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (k - 1), Nat.mul_assoc]
        omega
      omega

end CombinatorialPeeling

end GuardedPeeling
end Jellium
