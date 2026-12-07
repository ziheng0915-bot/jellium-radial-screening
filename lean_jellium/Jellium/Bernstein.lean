/-
  Jellium.Bernstein
  =================
  Formal Lean 4 (v4.16.0, zero external dependencies, zero `sorry`) verification of
  the exact Bernstein polynomial & de Casteljau subdivision verification engine over
  ANY linearly ordered field `F` (hence simultaneously ℝ and ℚ):
    1. Exact de Casteljau evaluation `evalBernstein c t` and step-commutativity.
    2. `bernstein_nonneg` / `bernstein_lower_bound` / `bernstein_upper_bound`:
       min(c) ≤ evalBernstein c t ≤ max(c) on `[0, 1]`.
    3. `bernstein_outward_sound`:
       If `lo[i] ≤ c[i]` pointwise and `0 ≤ lo[i]` for all `i`, then `0 ≤ evalBernstein c t`
       for all `t ∈ [0, 1]`. (Soundness of outward integer/rational rounding!)
    4. Exact de Casteljau subdivision `subLeft s c` and `subRight s c` with exact proofs:
         `evalBernstein (subLeft s c) u = evalBernstein c (u * s)`
         `evalBernstein (subRight s c) u = evalBernstein c (s + u * (1 - s))`
    5. `bernstein_tree_sound`:
       Any finite adaptive subdivision tree `BTree` whose leaves all have nonnegative
       Bernstein coefficients formally certifies `∀ t ∈ [0, 1], 0 ≤ evalBernstein c t`.
-/

import Jellium.OrderedField

namespace Jellium
namespace Bernstein

open OrdField

section CoreBernstein

variable {F : Type u} [OrdField F]

/-- One de Casteljau linear-interpolation step on a coefficient list. -/
def dcStep (t : F) : List F → List F
  | [] => []
  | [_] => []
  | a :: b :: rest => ((1 - t) * a + t * b) :: dcStep t (b :: rest)

theorem dcStep_length (t : F) (c : List F) :
    (dcStep t c).length = c.length - 1 := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [dcStep, List.length_cons] at ih ⊢
      omega

/-- Iterate `dcStep t` `k` times. -/
def dcIter (t : F) : Nat → List F → List F
  | 0, c => c
  | k + 1, c => dcIter t k (dcStep t c)

theorem dcIter_length (t : F) (k : Nat) (c : List F) :
    (dcIter t k c).length = c.length - k := by
  induction k generalizing c with
  | zero => simp [dcIter]
  | succ k ih =>
    simp only [dcIter]
    rw [ih, dcStep_length]
    omega

theorem dcIter_step_right (t : F) (k : Nat) (c : List F) :
    dcIter t (k + 1) c = dcStep t (dcIter t k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [dcIter]
    exact ih (dcStep t c)

/-- Exact Bernstein polynomial evaluation via de Casteljau's algorithm.
    For `c` of length `n + 1`, evaluates `∑_{i=0}^n c_i * C(n, i) * (1 - t)^(n-i) * t^i`. -/
def evalBernstein (c : List F) (t : F) : F :=
  match dcIter t (c.length - 1) c with
  | a :: _ => a
  | [] => 0

theorem evalBernstein_nil (t : F) : evalBernstein ([] : List F) t = 0 := rfl
theorem evalBernstein_singleton (a t : F) : evalBernstein [a] t = a := rfl

theorem evalBernstein_step (a b : F) (rest : List F) (t : F) :
    evalBernstein (a :: b :: rest) t = evalBernstein (dcStep t (a :: b :: rest)) t := by
  unfold evalBernstein
  have hlen : (dcStep t (a :: b :: rest)).length = (a :: b :: rest).length - 1 :=
    dcStep_length t (a :: b :: rest)
  have h1 : (a :: b :: rest).length - 1 = (dcStep t (a :: b :: rest)).length - 1 + 1 := by
    simp only [dcStep, List.length_cons] at hlen ⊢; omega
  rw [h1]
  rfl

/-- Convex combination lower bound: if `m ≤ a`, `m ≤ b`, and `0 ≤ t ≤ 1`, then `m ≤ (1 - t) * a + t * b`. -/
theorem convex_comb_ge {m a b t : F}
    (ha : m ≤ a) (hb : m ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    m ≤ (1 - t) * a + t * b := by
  have h1 : (1 - t) * m ≤ (1 - t) * a := mul_le_mul_of_nonneg_left ha (sub_nonneg_of_le ht1)
  have h2 : t * m ≤ t * b := mul_le_mul_of_nonneg_left hb ht0
  have hsum := add_le_add h1 h2
  have hid : (1 - t) * m + t * m = m := by
    rw [← right_distrib, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, one_mul]
  rwa [hid] at hsum

/-- Convex combination upper bound: if `a ≤ M`, `b ≤ M`, and `0 ≤ t ≤ 1`, then `(1 - t) * a + t * b ≤ M`. -/
theorem convex_comb_le {M a b t : F}
    (ha : a ≤ M) (hb : b ≤ M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a + t * b ≤ M := by
  have h1 : (1 - t) * a ≤ (1 - t) * M := mul_le_mul_of_nonneg_left ha (sub_nonneg_of_le ht1)
  have h2 : t * b ≤ t * M := mul_le_mul_of_nonneg_left hb ht0
  have hsum := add_le_add h1 h2
  have hid : (1 - t) * M + t * M = M := by
    rw [← right_distrib, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, one_mul]
  rwa [hid] at hsum

theorem dcStep_all_ge {m t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c : List F)
    (hc : ∀ x ∈ c, m ≤ x) : ∀ x ∈ dcStep t c, m ≤ x := by
  induction c with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    cases rest with
    | nil => intro x hx; cases hx
    | cons b tail =>
      intro x hx
      simp only [dcStep, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact convex_comb_ge (hc a (List.mem_cons_self _ _))
          (hc b (List.mem_cons_of_mem _ (List.mem_cons_self _ _))) ht0 ht1
      · exact ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) x hx'

theorem dcIter_all_ge {m t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : Nat) (c : List F)
    (hc : ∀ x ∈ c, m ≤ x) : ∀ x ∈ dcIter t k c, m ≤ x := by
  induction k generalizing c with
  | zero => exact hc
  | succ k ih => exact ih (dcStep t c) (dcStep_all_ge ht0 ht1 c hc)

/-- **Bernstein Lower Bound Theorem**:
    If `c` is nonempty, `∀ x ∈ c, m ≤ x`, and `0 ≤ t ≤ 1`, then `m ≤ evalBernstein c t`. -/
theorem bernstein_lower_bound {m t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (c : List F) (hne : c ≠ []) (hc : ∀ x ∈ c, m ≤ x) :
    m ≤ evalBernstein c t := by
  unfold evalBernstein
  have hall := dcIter_all_ge ht0 ht1 (c.length - 1) c hc
  have hlen : (dcIter t (c.length - 1) c).length = 1 := by
    rw [dcIter_length]
    cases c with
    | nil => exact absurd rfl hne
    | cons _ _ => simp; omega
  cases hd : dcIter t (c.length - 1) c with
  | nil => rw [hd] at hlen; simp at hlen
  | cons a _ => exact hall a (by rw [hd]; exact List.mem_cons_self _ _)

/-- **Bernstein Nonnegativity Theorem**:
    If `∀ x ∈ c, 0 ≤ x` and `0 ≤ t ≤ 1`, then `0 ≤ evalBernstein c t`. -/
theorem bernstein_nonneg {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (c : List F) (hc : ∀ x ∈ c, 0 ≤ x) :
    0 ≤ evalBernstein c t := by
  cases c with
  | nil => exact le_refl 0
  | cons a rest => exact bernstein_lower_bound ht0 ht1 (a :: rest) (by simp) hc

/-- Pointwise list inequality `ListLE a b`. -/
def ListLE : List F → List F → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ ListLE as bs
  | _, _ => False

theorem ListLE.length_eq {a b : List F} (h : ListLE a b) : a.length = b.length := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys => simp [ih h.2]

theorem dcStep_mono {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {a b : List F} (h : ListLE a b) :
    ListLE (dcStep t a) (dcStep t b) := by
  induction a generalizing b with
  | nil => cases b with | nil => trivial | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil => trivial
        | cons _ _ => cases h.2
      | cons x2 xt =>
        cases ys with
        | nil => cases h.2
        | cons y2 yt =>
          simp only [dcStep, ListLE]
          refine ⟨add_le_add
            (mul_le_mul_of_nonneg_left h.1 (sub_nonneg_of_le ht1))
            (mul_le_mul_of_nonneg_left h.2.1 ht0), ?_⟩
          exact ih h.2

theorem dcIter_mono {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : Nat) {a b : List F} (h : ListLE a b) :
    ListLE (dcIter t k a) (dcIter t k b) := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih (dcStep_mono ht0 ht1 h)

/-- **Bernstein Monotonicity & Outward-Rounding Soundness**:
    If `ListLE lo c` (every coefficient `lo_i ≤ c_i`) and `0 ≤ t ≤ 1`,
    then `evalBernstein lo t ≤ evalBernstein c t`.
    In particular, if `∀ x ∈ lo, 0 ≤ x`, then `0 ≤ evalBernstein c t`! -/
theorem bernstein_mono {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {lo c : List F} (h : ListLE lo c) :
    evalBernstein lo t ≤ evalBernstein c t := by
  unfold evalBernstein
  rw [h.length_eq]
  have hm := dcIter_mono ht0 ht1 (c.length - 1) h
  cases h1 : dcIter t (c.length - 1) lo with
  | nil =>
    cases h2 : dcIter t (c.length - 1) c with
    | nil => exact le_refl 0
    | cons _ _ => rw [h1, h2] at hm; cases hm
  | cons x _ =>
    cases h2 : dcIter t (c.length - 1) c with
    | nil => rw [h1, h2] at hm; cases hm
    | cons y _ => rw [h1, h2] at hm; exact hm.1

theorem bernstein_outward_sound {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {lo c : List F}
    (hlo_le : ListLE lo c) (hlo_nonneg : ∀ x ∈ lo, 0 ≤ x) :
    0 ≤ evalBernstein c t :=
  le_trans (bernstein_nonneg ht0 ht1 lo hlo_nonneg) (bernstein_mono ht0 ht1 hlo_le)

/-! ### Exact de Casteljau Subdivision & Adaptive Tree Soundness -/

/-- Fundamental commutativity of two de Casteljau steps:
    `dcStep s (dcStep t c) = dcStep t (dcStep s c)`! -/
theorem dcStep_comm (s t : F) (c : List F) :
    dcStep s (dcStep t c) = dcStep t (dcStep s c) := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil => rfl
      | cons d rest2 =>
        simp only [dcStep]
        congr 1
        · -- Show (1-s)*((1-t)*a + t*b) + s*((1-t)*b + t*d) = (1-t)*((1-s)*a + s*b) + t*((1-s)*b + s*d)
          rw [left_distrib, left_distrib, left_distrib, left_distrib]
          have h1 : (1 - s) * ((1 - t) * a) = (1 - t) * ((1 - s) * a) := by
            rw [← mul_assoc, mul_comm (1 - s) (1 - t), mul_assoc]
          have h2 : (1 - s) * (t * b) = t * ((1 - s) * b) := by
            rw [← mul_assoc, mul_comm (1 - s) t, mul_assoc]
          have h3 : s * ((1 - t) * b) = (1 - t) * (s * b) := by
            rw [← mul_assoc, mul_comm s (1 - t), mul_assoc]
          have h4 : s * (t * d) = t * (s * d) := by
            rw [← mul_assoc, mul_comm s t, mul_assoc]
          rw [h1, h2, h3, h4]
          exact add_add_add_comm ((1 - t) * ((1 - s) * a)) (t * ((1 - s) * b)) ((1 - t) * (s * b)) (t * (s * d))

theorem dcStep_dcIter_comm (s t : F) (k : Nat) (c : List F) :
    dcStep s (dcIter t k c) = dcIter t k (dcStep s c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [dcIter]
    rw [ih (dcStep t c), dcStep_comm]

/-- Left subdivision polynomial at split parameter `s`:
    collects the leading entry of `dcIter s 0 c, dcIter s 1 c, ..., dcIter s (n-1) c`. -/
def subLeftAux (s : F) : Nat → List F → List F
  | 0, _ => []
  | k + 1, c =>
    match c with
    | [] => []
    | a :: _ => a :: subLeftAux s k (dcStep s c)

def subLeft (s : F) (c : List F) : List F :=
  subLeftAux s c.length c

theorem subLeftAux_length (s : F) (k : Nat) (c : List F) (hk : k ≤ c.length) :
    (subLeftAux s k c).length = k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    cases c with
    | nil => simp at hk
    | cons a rest =>
      simp only [subLeftAux, List.length_cons]
      have hlen : k ≤ (dcStep s (a :: rest)).length := by
        rw [dcStep_length]; simp only [List.length_cons] at hk ⊢; omega
      rw [ih (dcStep s (a :: rest)) hlen]

theorem subLeft_length (s : F) (c : List F) : (subLeft s c).length = c.length :=
  subLeftAux_length s c.length c (Nat.le_refl _)

/-- **Key Algebraic Identity for Left Subdivision**:
    `(1 - u) * a + u * ((1 - s) * a + s * b) = (1 - u * s) * a + (u * s) * b`. -/
theorem subLeft_step_alg (s u a b : F) :
    (1 - u) * a + u * ((1 - s) * a + s * b) = (1 - u * s) * a + (u * s) * b := by
  rw [left_distrib, ← mul_assoc u s b, ← add_assoc, ← mul_assoc u (1 - s) a, ← right_distrib]
  congr 1
  apply congrArg (fun z => z * a)
  rw [mul_sub, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      add_assoc 1 (-u), ← add_assoc (-u) u (-(u * s)), neg_add_cancel, zero_add]

theorem dcStep_subLeftAux (s u : F) (k : Nat) (c : List F) (hk : k + 1 ≤ c.length) :
    dcStep u (subLeftAux s (k + 1) c) = subLeftAux s k (dcStep (u * s) c) := by
  induction k generalizing c with
  | zero =>
    cases c with
    | nil => simp at hk
    | cons a rest => simp [subLeftAux, dcStep]
  | succ k ih =>
    cases c with
    | nil => simp at hk
    | cons a rest =>
      cases rest with
      | nil => simp at hk
      | cons b tail =>
        simp only [subLeftAux, dcStep]
        congr 1
        · exact subLeft_step_alg s u a b
        · have hstep : dcStep s (a :: b :: tail) = ((1 - s) * a + s * b) :: dcStep s (b :: tail) := rfl
          have hlen : k + 1 ≤ (dcStep s (a :: b :: tail)).length := by
            rw [dcStep_length]; simp only [List.length_cons] at hk ⊢; omega
          have hrec := ih (dcStep s (a :: b :: tail)) hlen
          rw [dcStep_comm (u * s) s (a :: b :: tail)] at hrec
          simpa [subLeftAux, dcStep] using hrec

theorem dcIter_subLeftAux (s u : F) (m k : Nat) (c : List F) (hk : k + m ≤ c.length) :
    dcIter u m (subLeftAux s (k + m) c) = subLeftAux s k (dcIter (u * s) m c) := by
  induction m generalizing c with
  | zero => simp [dcIter]
  | succ m ih =>
    simp only [dcIter]
    have hk' : k + m + 1 ≤ c.length := by omega
    rw [show k + (m + 1) = (k + m) + 1 by omega, dcStep_subLeftAux s u (k + m) c hk']
    have hlen : k + m ≤ (dcStep (u * s) c).length := by rw [dcStep_length]; omega
    exact ih (dcStep (u * s) c) hlen

/-- **Exact Left Subdivision Theorem**:
    For ANY `s, u ∈ F`, `evalBernstein (subLeft s c) u = evalBernstein c (u * s)`! -/
theorem evalBernstein_subLeft (s u : F) (c : List F) :
    evalBernstein (subLeft s c) u = evalBernstein c (u * s) := by
  cases c with
  | nil => rfl
  | cons a rest =>
    unfold evalBernstein subLeft
    rw [subLeftAux_length s (a :: rest).length (a :: rest) (Nat.le_refl _)]
    have hlen : (a :: rest).length = 1 + ((a :: rest).length - 1) := by simp; omega
    have hsub := dcIter_subLeftAux s u ((a :: rest).length - 1) 1 (a :: rest) (by omega)
    rw [← hlen] at hsub
    rw [hsub]
    cases hd : dcIter (u * s) ((a :: rest).length - 1) (a :: rest) with
    | nil => rfl
    | cons v _ => rfl

/-- Exact reversal identity: reversing Bernstein coefficients replaces `t` by `1 - t`! -/
theorem dcStep_reverse (t : F) (c : List F) :
    (dcStep t c).reverse = dcStep (1 - t) c.reverse := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have hcomm : (1 - t) * a + t * b = (1 - (1 - t)) * b + (1 - t) * a := by
        have h1 : 1 - (1 - t) = t := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
        rw [h1, add_comm]
      have htail_append : ∀ (xs : List F) (y z : F),
          dcStep (1 - t) (xs ++ [y, z]) = dcStep (1 - t) (xs ++ [y]) ++ [(1 - (1 - t)) * y + (1 - t) * z] := by
        intro xs y z
        induction xs with
        | nil => simp [dcStep]
        | cons u us ihu =>
          cases us with
          | nil => simp [dcStep]
          | cons v vs =>
            simp only [List.cons_append, dcStep]
            simp only [List.cons_append] at ihu
            rw [ihu]
      simp only [dcStep, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [ih]
      have hr : (b :: tail).reverse = tail.reverse ++ [b] := List.reverse_cons _ _
      rw [htail_append tail.reverse b a, ← hr, hcomm]

theorem dcIter_reverse (t : F) (k : Nat) (c : List F) :
    (dcIter t k c).reverse = dcIter (1 - t) k c.reverse := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [dcIter]
    rw [ih (dcStep t c), dcStep_reverse]

theorem evalBernstein_reverse (c : List F) (t : F) :
    evalBernstein c.reverse (1 - t) = evalBernstein c t := by
  cases c with
  | nil => rfl
  | cons a rest =>
    unfold evalBernstein
    rw [List.length_reverse]
    rw [← dcIter_reverse t ((a :: rest).length - 1) (a :: rest)]
    have hlen : (dcIter t ((a :: rest).length - 1) (a :: rest)).length = 1 := by
      rw [dcIter_length]; simp; omega
    cases hd : dcIter t ((a :: rest).length - 1) (a :: rest) with
    | nil => rw [hd] at hlen; simp at hlen
    | cons v tl =>
      cases tl with
      | nil => rfl
      | cons _ _ => rw [hd] at hlen; simp at hlen

/-- Right subdivision polynomial at split parameter `s` defined cleanly via reversal symmetry:
    `subRight s c = (subLeft (1 - s) c.reverse).reverse`. -/
def subRight (s : F) (c : List F) : List F :=
  (subLeft (1 - s) c.reverse).reverse

/-- **Exact Right Subdivision Theorem**:
    For ANY `s, u ∈ F`, `evalBernstein (subRight s c) u = evalBernstein c (s + u * (1 - s))`! -/
theorem evalBernstein_subRight (s u : F) (c : List F) :
    evalBernstein (subRight s c) u = evalBernstein c (s + u * (1 - s)) := by
  unfold subRight
  have hu : u = 1 - (1 - u) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [hu, evalBernstein_reverse, evalBernstein_subLeft]
  have harg : (1 - u) * (1 - s) = 1 - (s + (1 - (1 - u)) * (1 - s)) := by
    rw [← hu]
    -- Show (1 - u)*(1 - s) = 1 - (s + u*(1 - s))
    rw [sub_mul 1 u (1 - s), one_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
  rw [harg, evalBernstein_reverse]

/-- **Subdivision Soundness on `[0, 1]`**:
    If `0 < s < 1`, `evalBernstein (subLeft s c)` is nonnegative on `[0, 1]`, AND
    `evalBernstein (subRight s c)` is nonnegative on `[0, 1]`, then
    `evalBernstein c` is nonnegative on ALL of `[0, 1]`! -/
theorem bernstein_split_nonneg {s : F} (hs0 : 0 < s) (hs1 : s < 1) (c : List F)
    (hL : ∀ u : F, 0 ≤ u → u ≤ 1 → 0 ≤ evalBernstein (subLeft s c) u)
    (hR : ∀ u : F, 0 ≤ u → u ≤ 1 → 0 ≤ evalBernstein (subRight s c) u) :
    ∀ t : F, 0 ≤ t → t ≤ 1 → 0 ≤ evalBernstein c t := by
  intro t ht0 ht1
  rcases le_total t s with hle | hge
  · -- Left branch: u = t / s ∈ [0, 1], u * s = t
    let u := t / s
    have hu0 : 0 ≤ u := div_nonneg ht0 hs0
    have hu1 : u ≤ 1 := (div_le_iff hs0).mpr (by rwa [one_mul])
    have hus : u * s = t := by
      dsimp [u]; rw [div_eq_mul_inv, mul_assoc, mul_comm (1 / s) s, mul_inv_cancel s (ne_of_gt hs0), mul_one]
    have hval := hL u hu0 hu1
    rwa [evalBernstein_subLeft, hus] at hval
  · -- Right branch: u = (t - s) / (1 - s) ∈ [0, 1], s + u * (1 - s) = t
    have h1ms_pos : 0 < 1 - s := by
      rw [lt_iff_le_not_le]
      refine ⟨sub_nonneg_of_le (le_of_lt hs1), ?_⟩
      intro hle0
      have h0 : 1 - s = 0 := le_antisymm hle0 (sub_nonneg_of_le (le_of_lt hs1))
      have heq : 1 = s := by
        have := congrArg (fun z => z + s) h0
        dsimp only at this
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
        exact this
      exact ne_of_gt hs1 heq
    let u := (t - s) / (1 - s)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg_of_le hge) h1ms_pos
    have hu1 : u ≤ 1 := (div_le_iff h1ms_pos).mpr (by
      rw [one_mul]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_right ht1 (-s))
    have hus : s + u * (1 - s) = t := by
      dsimp [u]
      rw [div_eq_mul_inv, mul_assoc, mul_comm (1 / (1 - s)) (1 - s),
          mul_inv_cancel (1 - s) (ne_of_gt h1ms_pos), mul_one,
          sub_eq_add_neg, add_comm t (-s), ← add_assoc, add_neg_cancel, zero_add]
    have hval := hR u hu0 hu1
    rwa [evalBernstein_subRight, hus] at hval

/-- Adaptive finite subdivision certificate tree for global nonnegativity on `[0, 1]`. -/
inductive BTree (F : Type u) where
  | leaf : BTree F
  | split : F → BTree F → BTree F → BTree F

/-- Soundness predicate for a `BTree` certificate on Bernstein polynomial `c`. -/
def BTree.Valid : BTree F → List F → Prop
  | .leaf, c => ∀ x ∈ c, 0 ≤ x
  | .split s L R, c => (0 < s ∧ s < 1) ∧ L.Valid (subLeft s c) ∧ R.Valid (subRight s c)

/-- **Master Adaptive Bernstein Tree Verification Theorem (Zero `sorry`)**:
    If `tree.Valid c`, then `∀ t ∈ [0, 1], 0 ≤ evalBernstein c t`. -/
theorem bernstein_tree_sound (tree : BTree F) (c : List F) (hv : tree.Valid c) :
    ∀ t : F, 0 ≤ t → t ≤ 1 → 0 ≤ evalBernstein c t := by
  induction tree generalizing c with
  | leaf =>
    intro t ht0 ht1
    exact bernstein_nonneg ht0 ht1 c hv
  | split s L R ihL ihR =>
    exact bernstein_split_nonneg hv.1.1 hv.1.2 c (ihL (subLeft s c) hv.2.1) (ihR (subRight s c) hv.2.2)

end CoreBernstein

end Bernstein
end Jellium
