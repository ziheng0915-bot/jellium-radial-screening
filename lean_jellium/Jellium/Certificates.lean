/-
  Jellium.Certificates
  ====================
  Kernel-verified (`decide`, zero `native_decide`, zero `sorry`) finite certificate
  checks for 3D classical Coulomb jellium radial screening:
    1. Reflection-sound integer midpoint Bernstein tree checker (`checkBTree` / `checkBTree_sound`)
       over any linearly ordered field `F` via `Jellium.Bernstein`.
    2. Kernel-checked nonnegativity on `[0, 1]` of the outward-rounded-down integer Bernstein
       vectors of `-P` for Delsarte k=15 and k=16 (`delsarte15_bernstein_nonneg`,
       `delsarte16_bernstein_nonneg`), lifting to `∀ t ∈ [0, 1], 0 ≤ evalBernstein ... t`
       over any `OrdField F` (the Legendre-to-Bernstein conversion and rounding bounds are
       verified independently in the Python referee supplement).
    3. Scalar inequalities used in the four-colour Gram rank-3 obstruction and the numerical
       Erdős–Szekeres recurrence `ramseyRec 3 4 = 10` (supporting the sufficient bound `R(3, 4) ≤ 10`).
    4. Exact band-geometry (Lemma 4 golden ratio + Musin–Tarasov angular cosine), normalization,
       and similarity-scaled multi-pole + guard objective arithmetic for the degree-168 guarded
       physical screen (`physical_screen168.json`): all 164 ordinary bands valid, all 169
       coefficients normalized, and `C_MB ≤ 1448089485043 / 10^12`.
-/

import Jellium.OrderedField
import Jellium.GuardedPeeling
import Jellium.Bernstein
import Jellium.CertData

namespace Jellium
namespace Certificates

open OrdField
open Bernstein
open CertData

/-! ### Part 1: Canonical Ring Homomorphism `ofNat` / `ofInt` into Any `OrdField F` -/

section Homomorphism

variable {F : Type u} [OrdField F]

def ofNatF : Nat → F
  | 0 => 0
  | n + 1 => ofNatF n + 1

def ofIntF : Int → F
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => -(ofNatF (n + 1))

theorem ofNatF_zero : (ofNatF 0 : F) = 0 := rfl
theorem ofNatF_one : (ofNatF 1 : F) = 1 := by simp [ofNatF, zero_add]
theorem ofNatF_two : (ofNatF 2 : F) = 1 + 1 := by simp [ofNatF, zero_add]

theorem ofNatF_add (a b : Nat) : (ofNatF (a + b) : F) = ofNatF a + ofNatF b := by
  induction b with
  | zero => simp [ofNatF, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, ofNatF, ih, ofNatF, add_assoc]

theorem ofNatF_mul (a b : Nat) : (ofNatF (a * b) : F) = ofNatF a * ofNatF b := by
  induction b with
  | zero => simp [ofNatF, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNatF_add, ih, ofNatF, left_distrib, mul_one]

theorem ofNatF_nonneg (n : Nat) : (0 : F) ≤ ofNatF n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg ih zero_le_one

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : (0 : F) < ofNatF n := by
  cases n with
  | zero => simp at hn
  | succ k =>
    rw [ofNatF, add_comm]
    exact add_pos_of_pos_of_nonneg zero_lt_one (ofNatF_nonneg k)

theorem ofNatF_lt_ofNatF {a b : Nat} (h : a < b) : (ofNatF a : F) < ofNatF b := by
  have hd : ∃ d, 0 < d ∧ b = a + d := ⟨b - a, by omega, by omega⟩
  rcases hd with ⟨d, hdpos, rfl⟩
  rw [ofNatF_add]
  have hdp : (0 : F) < ofNatF d := ofNatF_pos hdpos
  rw [lt_iff_le_not_le]
  constructor
  · have := add_le_add_left (le_of_lt hdp) (ofNatF a)
    rwa [add_zero] at this
  · intro hle
    have h1 := add_le_add_left hle (-(ofNatF a))
    rw [← add_assoc, neg_add_cancel, zero_add] at h1
    exact not_le_of_lt hdp h1

theorem ofNatF_le_ofNatF {a b : Nat} (h : a ≤ b) : (ofNatF a : F) ≤ ofNatF b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (ofNatF_lt_ofNatF hlt)

theorem ofIntF_nonneg {z : Int} (hz : 0 ≤ z) : (0 : F) ≤ ofIntF z := by
  cases z with
  | ofNat n => exact ofNatF_nonneg n
  | negSucc n => omega

theorem ofIntF_add (a b : Int) : (ofIntF (a + b) : F) = ofIntF a + ofIntF b := by
  have hneg_add_nat : ∀ m n : Nat, (ofIntF (Int.ofNat m + Int.negSucc n) : F) = ofNatF m + -(ofNatF (n + 1)) := by
    intro m n
    by_cases h : n + 1 ≤ m
    · have hk : m = (m - (n + 1)) + (n + 1) := by omega
      have hint : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        change (m : Int) + -((n + 1 : Nat) : Int) = ((m - (n + 1) : Nat) : Int)
        omega
      rw [hint, ofIntF]
      have hstep : (ofNatF m : F) + -(ofNatF (n + 1)) = ofNatF (m - (n + 1)) := by
        rw [hk, ofNatF_add, add_assoc, add_neg_cancel, add_zero]
        exact congrArg ofNatF (by omega)
      exact hstep.symm
    · have hk : n + 1 = (n - m + 1) + m := by omega
      have hint : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        change (m : Int) + -((n + 1 : Nat) : Int) = -((n - m + 1 : Nat) : Int)
        omega
      rw [hint, ofIntF]
      have hstep : (ofNatF m : F) + -(ofNatF (n + 1)) = -(ofNatF (n - m + 1)) := by
        rw [hk, ofNatF_add, neg_add, add_comm (-(ofNatF (n - m + 1))), ← add_assoc, add_neg_cancel, zero_add]
      exact hstep.symm
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatF_add m n
    | negSucc n => exact hneg_add_nat m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, add_comm]
      exact hneg_add_nat n m
    | negSucc n =>
      have hint : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -((m + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = -((m + n + 2 : Nat) : Int)
        omega
      rw [hint, ofIntF, ofIntF, ofIntF]
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, ofNatF_add, neg_add]

theorem ofIntF_mul_two (a : Int) : (ofIntF (a * 2) : F) = (1 + 1) * ofIntF a := by
  have h : a * 2 = a + a := by omega
  rw [h, ofIntF_add, right_distrib, one_mul]

/-- Power of 2 in `F`. -/
def pow2F : Nat → F
  | 0 => 1
  | k + 1 => (1 + 1) * pow2F k

theorem pow2F_pos (k : Nat) : (0 : F) < pow2F k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos (add_pos zero_lt_one zero_lt_one) ih

theorem pow2F_add (a b : Nat) : (pow2F (a + b) : F) = pow2F a * pow2F b := by
  induction a with
  | zero => simp [pow2F, one_mul]
  | succ a ih =>
    rw [Nat.succ_add, pow2F, ih, pow2F, mul_assoc]

theorem ofIntF_mul_nat (n : Nat) (x : Int) :
    (ofIntF (x * Int.ofNat n) : F) = ofNatF n * ofIntF x := by
  induction n with
  | zero =>
    have h0 : x * Int.ofNat 0 = 0 := Int.mul_zero x
    rw [h0, ofNatF_zero, zero_mul]; rfl
  | succ n ih =>
    have h1 : x * Int.ofNat (n + 1) = x * Int.ofNat n + x := by
      have : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [this, Int.mul_add, Int.mul_one]
    rw [h1, ofIntF_add, ih, ofNatF, right_distrib, one_mul]

theorem ofNatF_pow2 (k : Nat) : (ofNatF (Nat.pow 2 k) : F) = pow2F k := by
  induction k with
  | zero => exact ofNatF_one
  | succ k ih =>
    have hp : Nat.pow 2 (k + 1) = 2 * Nat.pow 2 k := by
      change Nat.pow 2 k * 2 = 2 * Nat.pow 2 k
      exact Nat.mul_comm _ _
    rw [hp, ofNatF_mul, ofNatF_two, ih, pow2F]

/-- Multiply an integer by `2^k` using GMP-backed `Nat.pow` and `Int.mul` in the Lean kernel. -/
def mulPow2Int (k : Nat) (x : Int) : Int :=
  x * Int.ofNat (Nat.pow 2 k)

theorem ofIntF_mulPow2Int (k : Nat) (x : Int) :
    (ofIntF (mulPow2Int k x) : F) = pow2F k * ofIntF x := by
  unfold mulPow2Int
  rw [ofIntF_mul_nat, ofNatF_pow2]

/-! ### Part 2: Exact Integer de Casteljau Subdivision & Formal Reflection Soundness -/

/-- One unnormalized integer midpoint de Casteljau step: `(a, b) ↦ a + b` (= `2 * dcStep (1/2)`). -/
def intStep : List Int → List Int
  | [] => []
  | [_] => []
  | a :: b :: rest => (a + b) :: intStep (b :: rest)

theorem intStep_length (c : List Int) : (intStep c).length = c.length - 1 := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail => simp only [intStep, List.length_cons] at ih ⊢; omega

theorem one_sub_half : (1 : F) - 1 / (1 + 1) = 1 / (1 + 1) := by
  have h2_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have h2_ne : (1 + 1 : F) ≠ 0 := ne_of_gt h2_pos
  have hmul : (1 + 1) * ((1 : F) - 1 / (1 + 1)) = 1 := by
    rw [mul_sub (1 + 1) 1 (1 / (1 + 1)), mul_one, mul_inv_cancel (1 + 1) h2_ne,
        sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  have hdiv := congrArg (fun z => (1 / (1 + 1)) * z) hmul
  dsimp only at hdiv
  rw [← mul_assoc (1 / (1 + 1)) (1 + 1) (1 - 1 / (1 + 1)),
      mul_comm (1 / (1 + 1)) (1 + 1), mul_inv_cancel (1 + 1) h2_ne,
      one_mul, mul_one] at hdiv
  exact hdiv

/-- Helper: `(1/2) * x + (1/2) * y` vs `x + y`. -/
theorem half_step_eq (a b : F) :
    let h : F := 1 / (1 + 1)
    (1 + 1) * ((1 - h) * a + h * b) = a + b := by
  have h2_ne : (1 + 1 : F) ≠ 0 := ne_of_gt (add_pos zero_lt_one zero_lt_one)
  dsimp only
  rw [one_sub_half, ← left_distrib (1 / (1 + 1)), ← mul_assoc, mul_inv_cancel (1 + 1) h2_ne, one_mul]

/-- Scaling a Bernstein list by `k` commutes with `dcStep`. -/
theorem dcStep_map_mul (s k : F) (c : List F) :
    dcStep s (c.map (fun x => k * x)) = (dcStep s c).map (fun x => k * x) := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.map, dcStep]
      congr 1
      rw [left_distrib, ← mul_assoc (1 - s) k a, mul_comm (1 - s) k, mul_assoc,
          ← mul_assoc s k b, mul_comm s k, mul_assoc]

theorem dcIter_map_mul (s k : F) (m : Nat) (c : List F) :
    dcIter s m (c.map (fun x => k * x)) = (dcIter s m c).map (fun x => k * x) := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    simp only [dcIter]
    rw [dcStep_map_mul, ih]

theorem evalBernstein_map_mul (k t : F) (c : List F) :
    evalBernstein (c.map (fun x => k * x)) t = k * evalBernstein c t := by
  unfold evalBernstein
  rw [List.length_map, dcIter_map_mul]
  cases dcIter t (c.length - 1) c with
  | nil => simp [mul_zero]
  | cons a _ => rfl

/-- Exact bridge: `intStep` mapped to `F` is `2 * dcStep (1/2)`! -/
theorem intStep_toF (c : List Int) :
    (intStep c).map (ofIntF (F := F)) =
      (dcStep (1 / (1 + 1)) (c.map ofIntF)).map (fun x => (1 + 1) * x) := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [intStep, List.map, dcStep]
      congr 1
      rw [ofIntF_add, half_step_eq]

/-- Integer left subdivision matching `referee/bernstein.py`:
    entry `i` is `2^(n - i)` times the head after `i` `intStep`s! -/
def intSubLeftAux : Nat → List Int → List Int
  | 0, _ => []
  | k + 1, c =>
    match c with
    | [] => []
    | a :: _ => mulPow2Int k a :: intSubLeftAux k (intStep c)

def intSubLeft (c : List Int) : List Int :=
  intSubLeftAux c.length c

def intSubRight (c : List Int) : List Int :=
  (intSubLeft c.reverse).reverse

/-- Exact scaling identity: `intSubLeftAux k c` in `F` equals `2^(k - 1) * subLeftAux (1/2) k c`! -/
theorem intSubLeftAux_toF (k : Nat) (c : List Int) :
    (intSubLeftAux k c).map (ofIntF (F := F)) =
      (subLeftAux (1 / (1 + 1)) k (c.map ofIntF)).map (fun x => pow2F (k - 1) * x) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    cases c with
    | nil => rfl
    | cons a rest =>
      simp only [intSubLeftAux, subLeftAux, List.map, Nat.add_sub_cancel]
      congr 1
      · exact ofIntF_mulPow2Int k a
      · rw [ih (intStep (a :: rest)), intStep_toF]
        -- Show subLeftAux (1/2) k (L.map ((1+1)*·)) = (subLeftAux (1/2) k L).map ((1+1)*·)
        have hsub_mul : ∀ (m : Nat) (s lam : F) (L : List F),
            subLeftAux s m (L.map (fun x => lam * x)) = (subLeftAux s m L).map (fun x => lam * x) := by
          intro m s lam
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro L
            cases L with
            | nil => rfl
            | cons x xs =>
              simp only [List.map, subLeftAux]
              rw [← List.map_cons, dcStep_map_mul, ihm]
        rw [hsub_mul k (1 / (1 + 1)) (1 + 1), List.map_map]
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          apply congrArg (fun f => List.map f _)
          funext x
          dsimp [Function.comp]
          rw [pow2F, ← mul_assoc, mul_comm (pow2F k') (1 + 1), mul_assoc]

theorem intSubLeft_toF (c : List Int) :
    (intSubLeft c).map (ofIntF (F := F)) =
      (subLeft (1 / (1 + 1)) (c.map ofIntF)).map (fun x => pow2F (c.length - 1) * x) := by
  unfold intSubLeft subLeft
  rw [List.length_map]
  exact intSubLeftAux_toF c.length c

theorem intSubRight_toF (c : List Int) :
    (intSubRight c).map (ofIntF (F := F)) =
      (subRight (1 / (1 + 1)) (c.map ofIntF)).map (fun x => pow2F (c.length - 1) * x) := by
  unfold intSubRight subRight
  rw [one_sub_half, List.map_reverse, intSubLeft_toF, List.length_reverse, List.map_reverse, List.map_reverse]

/-- Fast linear factorial (GMP-backed in Lean kernel, zero expression duplication). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Kernel-fast binomial coefficient `n! / (k! * (n - k)!)`. -/
def chooseFast (n k : Nat) : Nat :=
  fact n / (fact k * fact (n - k))

/-- Standard Pascal recursive binomial coefficient (for clean inductive proofs). -/
def chooseRec : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseRec n k + chooseRec n (k + 1)

theorem chooseRec_gt {n k : Nat} (h : n < k) : chooseRec n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [chooseRec]
      rw [ih (by omega), ih (by omega)]

theorem chooseRec_self (n : Nat) : chooseRec n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chooseRec, ih, chooseRec_gt (Nat.lt_succ_self n)]

theorem chooseRec_mul_fact (n k : Nat) (hk : k ≤ n) :
    chooseRec n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero => simp [chooseRec, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [chooseRec_self, fact]
      · have hlt : k < n := by omega
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        simp only [chooseRec, Nat.succ_sub_succ_eq_sub]
        rw [Nat.add_mul]
        have term1 : chooseRec n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          calc chooseRec n k * (fact (k + 1) * fact (n - k))
              = chooseRec n k * (((k + 1) * fact k) * fact (n - k)) := rfl
            _ = (k + 1) * (chooseRec n k * (fact k * fact (n - k))) := by
                rw [Nat.mul_assoc (k + 1), Nat.mul_left_comm]
            _ = (k + 1) * fact n := by rw [h1]
        have term2 : chooseRec n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hf0 : fact (n - (k + 1) + 1) = (n - (k + 1) + 1) * fact (n - (k + 1)) := rfl
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by rwa [← hnk] at hf0
          calc chooseRec n (k + 1) * (fact (k + 1) * fact (n - k))
              = chooseRec n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) := by rw [hf]
            _ = (n - k) * (chooseRec n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                rw [Nat.mul_left_comm (fact (k + 1)), Nat.mul_left_comm]
            _ = (n - k) * fact n := by rw [h2]
        rw [term1, term2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem chooseFast_eq_chooseRec {n k : Nat} (hk : k ≤ n) :
    chooseFast n k = chooseRec n k := by
  unfold chooseFast
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  rw [← chooseRec_mul_fact n k hk, Nat.mul_div_cancel _ hpos]

/-- Kernel-fast one-step binomial left/right midpoint subdivision (`O(n²)` linear folds, zero duplication!). -/
def dotBinomAux (k : Nat) (c : List Int) : Nat → Int → Int
  | 0, acc => acc + c.getD 0 0
  | j + 1, acc => dotBinomAux k c j (acc + Int.ofNat (chooseFast k (j + 1)) * c.getD (j + 1) 0)

def dotBinom (k : Nat) (c : List Int) : Int :=
  dotBinomAux k c k 0

def intSubLeftB (c : List Int) : List Int :=
  let n := c.length - 1
  (List.range c.length).map (fun k => mulPow2Int (n - k) (dotBinom k c))

def intSubRightB (c : List Int) : List Int :=
  (intSubLeftB c.reverse).reverse

/-- Inductive sum `∑_{j=0}^m C(k, j) * c[i + j]` for proving `intSubLeftB = intSubLeft`. -/
def sumBinom (k i : Nat) (c : List Int) : Nat → Int
  | 0 => Int.ofNat (chooseRec k 0) * c.getD i 0
  | m + 1 => sumBinom k i c m + Int.ofNat (chooseRec k (m + 1)) * c.getD (i + m + 1) 0

theorem dotBinomAux_shift (k : Nat) (c : List Int) (m : Nat) (acc : Int) :
    dotBinomAux k c m acc = acc + dotBinomAux k c m 0 := by
  induction m generalizing acc with
  | zero => simp only [dotBinomAux]; omega
  | succ m ih =>
    simp only [dotBinomAux]
    rw [ih (acc + _), ih (0 + _)]
    omega

theorem dotBinomAux_eq_sumBinom (k : Nat) (c : List Int) (m : Nat) (hm : m ≤ k) :
    dotBinomAux k c m 0 = sumBinom k 0 c m := by
  induction m with
  | zero => simp [dotBinomAux, sumBinom, chooseRec]
  | succ m ih =>
    simp only [dotBinomAux, sumBinom]
    rw [dotBinomAux_shift, ih (by omega), chooseFast_eq_chooseRec hm]
    simp only [Nat.zero_add]
    omega

theorem dotBinom_eq_sumBinom (k : Nat) (c : List Int) :
    dotBinom k c = sumBinom k 0 c k :=
  dotBinomAux_eq_sumBinom k c k (Nat.le_refl k)

/-- Iterate `intStep` `k` times. -/
def intIter : Nat → List Int → List Int
  | 0, c => c
  | k + 1, c => intIter k (intStep c)

theorem intStep_getD (c : List Int) (i : Nat) (hi : i + 1 < c.length) :
    (intStep c).getD i 0 = c.getD i 0 + c.getD (i + 1) 0 := by
  induction c generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b tail =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [intStep, List.getD_cons_succ]
        exact ih i' (by simp only [List.length_cons] at hi ⊢; omega)

theorem sumBinom_add (k i : Nat) (c : List Int) (m : Nat) (hm : m ≤ k)
    (hi : i + m + 1 < c.length) :
    sumBinom k i (intStep c) m =
      sumBinom k i c m +
        (match m with
         | 0 => Int.ofNat (chooseRec k 0) * c.getD (i + 1) 0
         | _ + 1 => sumBinom k (i + 1) c m) := by
  -- Cleaner: directly prove sumBinom k i (intStep c) m = sumBinom k i c m + sumBinom k (i + 1) c m
  have h : ∀ n, n ≤ k → i + n + 1 < c.length →
      sumBinom k i (intStep c) n = sumBinom k i c n + sumBinom k (i + 1) c n := by
    intro n hn hin
    induction n with
    | zero =>
      simp only [sumBinom]
      rw [intStep_getD c i hin, Int.mul_add]
    | succ n ihn =>
      simp only [sumBinom]
      rw [ihn (by omega) (by omega), intStep_getD c (i + n + 1) (by omega), Int.mul_add]
      have hidx : i + 1 + n + 1 = i + n + 1 + 1 := by omega
      rw [hidx]
      omega
  cases m with
  | zero => exact h 0 hm hi
  | succ m' => exact h (m' + 1) hm hi

theorem sumBinom_pascal (k i : Nat) (c : List Int) (m : Nat) :
    sumBinom (k + 1) i c (m + 1) =
      sumBinom k i c m + sumBinom k (i + 1) c m +
        Int.ofNat (chooseRec k (m + 1)) * c.getD (i + m + 1) 0 := by
  induction m with
  | zero =>
    simp only [sumBinom, chooseRec, Nat.add_zero, Nat.zero_add]
    have hadd : Int.ofNat (1 + chooseRec k 1) = Int.ofNat 1 + Int.ofNat (chooseRec k 1) := rfl
    rw [hadd, Int.add_mul]
    omega
  | succ m ih =>
    have hL : sumBinom (k + 1) i c (m + 1 + 1) =
        sumBinom (k + 1) i c (m + 1) + Int.ofNat (chooseRec (k + 1) (m + 2)) * c.getD (i + m + 2) 0 := rfl
    have hR1 : sumBinom k i c (m + 1) =
        sumBinom k i c m + Int.ofNat (chooseRec k (m + 1)) * c.getD (i + m + 1) 0 := rfl
    have hR2 : sumBinom k (i + 1) c (m + 1) =
        sumBinom k (i + 1) c m + Int.ofNat (chooseRec k (m + 1)) * c.getD (i + m + 2) 0 := by
      simp only [sumBinom]
      have hidx2 : i + 1 + m + 1 = i + m + 2 := by omega
      rw [hidx2]
    have hC : Int.ofNat (chooseRec (k + 1) (m + 2)) =
        Int.ofNat (chooseRec k (m + 1)) + Int.ofNat (chooseRec k (m + 2)) := rfl
    have hidx : i + (m + 1) + 1 = i + m + 2 := by omega
    have hm2 : m + 1 + 1 = m + 2 := by omega
    rw [hL, ih, hR1, hR2, hC, Int.add_mul, hidx, hm2]
    omega

theorem intIter_getD (k : Nat) (c : List Int) (i : Nat) (hi : i + k < c.length) :
    (intIter k c).getD i 0 = sumBinom k i c k := by
  induction k generalizing c i with
  | zero => simp [intIter, sumBinom, chooseRec]
  | succ k ih =>
    simp only [intIter]
    have hlen : i + k < (intStep c).length := by rw [intStep_length]; omega
    rw [ih (intStep c) i hlen]
    have hstep : sumBinom k i (intStep c) k = sumBinom k i c k + sumBinom k (i + 1) c k := by
      have := sumBinom_add k i c k (Nat.le_refl k) hi
      cases k with
      | zero => simpa [sumBinom] using this
      | succ k' => exact this
    rw [hstep, sumBinom_pascal, chooseRec_gt (Nat.lt_succ_self k)]
    simp

theorem intSubLeftAux_getD (m : Nat) (c : List Int) (k : Nat) (hk : k < m) (hm : m ≤ c.length) :
    (intSubLeftAux m c).getD k 0 = mulPow2Int (m - 1 - k) ((intIter k c).getD 0 0) := by
  induction m generalizing c k with
  | zero => omega
  | succ m ih =>
    cases c with
    | nil => simp at hm
    | cons a rest =>
      cases k with
      | zero => simp [intSubLeftAux, intIter]
      | succ k' =>
        simp only [intSubLeftAux, List.getD_cons_succ, intIter]
        have hlen : m ≤ (intStep (a :: rest)).length := by
          rw [intStep_length]; simp only [List.length_cons] at hm ⊢; omega
        rw [ih (intStep (a :: rest)) k' (by omega) hlen]
        have hsub : m + 1 - 1 - (k' + 1) = m - 1 - k' := by omega
        rw [hsub]

theorem intSubLeftAux_length (m : Nat) (c : List Int) (hm : m ≤ c.length) :
    (intSubLeftAux m c).length = m := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    cases c with
    | nil => simp at hm
    | cons a rest =>
      simp only [intSubLeftAux, List.length_cons]
      have hlen : m ≤ (intStep (a :: rest)).length := by
        rw [intStep_length]; simp only [List.length_cons] at hm ⊢; omega
      rw [ih (intStep (a :: rest)) hlen]

/-- Exact equality between kernel-fast `intSubLeftB` and recursive `intSubLeft`! -/
theorem intSubLeftB_eq_intSubLeft (c : List Int) : intSubLeftB c = intSubLeft c := by
  have hlenB : (intSubLeftB c).length = c.length := by
    unfold intSubLeftB; simp
  have hlenR : (intSubLeft c).length = c.length :=
    intSubLeftAux_length c.length c (Nat.le_refl _)
  apply List.ext_getElem (by rw [hlenB, hlenR])
  intro k hk1 hk2
  have hk : k < c.length := by rw [hlenB] at hk1; exact hk1
  have h1 : (intSubLeftB c)[k]'hk1 = (intSubLeftB c).getD k 0 := by simp [List.getD_eq_getElem?_getD, hk1]
  have h2 : (intSubLeft c)[k]'hk2 = (intSubLeft c).getD k 0 := by simp [List.getD_eq_getElem?_getD, hk2]
  rw [h1, h2]
  have hgetB : (intSubLeftB c).getD k 0 = mulPow2Int (c.length - 1 - k) (dotBinom k c) := by
    unfold intSubLeftB
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hgetB, intSubLeft, intSubLeftAux_getD c.length c k hk (Nat.le_refl _),
      intIter_getD k c 0 (by omega), dotBinom_eq_sumBinom]

theorem intSubRightB_eq_intSubRight (c : List Int) : intSubRightB c = intSubRight c := by
  unfold intSubRightB intSubRight
  rw [intSubLeftB_eq_intSubLeft]

/-- Fast flat-certificate checker: checks ONE binomial subdivision step per split node! -/
def checkBTree : IntBTree → List Int → Bool
  | .leaf, c => c.all (fun x => decide (0 ≤ x))
  | .split cL cR L R, c =>
    decide (cL = intSubLeftB c) && decide (cR = intSubRightB c) &&
    checkBTree L cL && checkBTree R cR

/-- **Reflection Soundness Theorem (`checkBTree_sound`, Zero `sorry`)**:
    Whenever `checkBTree tree c = true`, the Bernstein polynomial `c` is globally nonnegative
    on `[0, 1]` over EVERY linearly ordered field `F` (including ℝ)! -/
theorem checkBTree_sound (tree : IntBTree) (c : List Int)
    (hok : checkBTree tree c = true) :
    ∀ t : F, 0 ≤ t → t ≤ 1 → 0 ≤ evalBernstein (c.map ofIntF) t := by
  induction tree generalizing c with
  | leaf =>
    simp only [checkBTree] at hok
    intro t ht0 ht1
    apply bernstein_nonneg ht0 ht1
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hdec : decide (0 ≤ x) = true := List.all_eq_true.mp hok x hx
    exact ofIntF_nonneg (of_decide_eq_true hdec)
  | split cL cR L R ihL ihR =>
    simp only [checkBTree, Bool.and_eq_true] at hok
    have hcL : cL = intSubLeft c := by
      rw [← intSubLeftB_eq_intSubLeft]; exact of_decide_eq_true hok.1.1.1
    have hcR : cR = intSubRight c := by
      rw [← intSubRightB_eq_intSubRight]; exact of_decide_eq_true hok.1.1.2
    have h2_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one
    have hs0 : (0 : F) < 1 / (1 + 1) := inv_pos h2_pos
    have hs1 : (1 : F) / (1 + 1) < 1 := by
      rw [lt_iff_le_not_le]
      constructor
      · rw [div_le_iff h2_pos, one_mul]
        have := add_le_add_left zero_le_one (1 : F)
        rwa [add_zero] at this
      · intro hle
        have h1 := (le_div_iff h2_pos).mp hle
        rw [one_mul] at h1
        have h2 := add_le_add_left h1 (-1 : F)
        rw [← add_assoc, neg_add_cancel, zero_add] at h2
        exact not_le_of_lt zero_lt_one h2
    have hpow_pos : (0 : F) < pow2F (c.length - 1) := pow2F_pos _
    apply bernstein_split_nonneg hs0 hs1 (c.map ofIntF)
    · intro u hu0 hu1
      have hL := ihL cL hok.1.2 u hu0 hu1
      rw [hcL, intSubLeft_toF, evalBernstein_map_mul] at hL
      have hdiv := div_nonneg hL hpow_pos
      rwa [div_eq_mul_inv, mul_comm (pow2F _), mul_assoc,
           mul_inv_cancel _ (ne_of_gt hpow_pos), mul_one] at hdiv
    · intro u hu0 hu1
      have hR := ihR cR hok.2 u hu0 hu1
      rw [hcR, intSubRight_toF, evalBernstein_map_mul] at hR
      have hdiv := div_nonneg hR hpow_pos
      rwa [div_eq_mul_inv, mul_comm (pow2F _), mul_assoc,
           mul_inv_cancel _ (ne_of_gt hpow_pos), mul_one] at hdiv

end Homomorphism

/-! ### Part 3: Kernel-Verified Nonnegativity of Rounded-Down Negated Delsarte k=15 and k=16 Polynomials -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Exact kernel verification (19 adaptive Bernstein boxes, degree 24):
    the stored outward-rounded-down integer Bernstein vector of `-P` for Delsarte k=15
    is nonnegative on `[0, 1]` (corresponding to `P ≤ 0` on `[-1, s_15]`). -/
theorem delsarte15_bernstein_check : checkBTree delsarte15_tree delsarte15_bernLo = true := by
  decide

/-- Exact kernel verification (9 adaptive Bernstein boxes, degree 24):
    the stored outward-rounded-down integer Bernstein vector of `-P` for Delsarte k=16
    is nonnegative on `[0, 1]` (corresponding to `P ≤ 0` on `[-1, s_16]`). -/
theorem delsarte16_bernstein_check : checkBTree delsarte16_tree delsarte16_bernLo = true := by
  decide

theorem delsarte15_bernstein_nonneg {F : Type u} [OrdField F] :
    ∀ t : F, 0 ≤ t → t ≤ 1 → 0 ≤ evalBernstein (delsarte15_bernLo.map ofIntF) t :=
  checkBTree_sound delsarte15_tree delsarte15_bernLo delsarte15_bernstein_check

theorem delsarte16_bernstein_nonneg {F : Type u} [OrdField F] :
    ∀ t : F, 0 ≤ t → t ≤ 1 → 0 ≤ evalBernstein (delsarte16_bernLo.map ofIntF) t :=
  checkBTree_sound delsarte16_tree delsarte16_bernLo delsarte16_bernstein_check

/-! ### Part 4: Four-Colour Gram Scalar Inequalities & Numerical Ramsey Recurrence (`R(3,4) ≤ 10`) -/

/-- Numerical Erdős–Szekeres recurrence giving an upper bound on `R(a, b)`:
    `ramseyRec 3 4 = 10` supports the sufficient bound `R(3, 4) ≤ 10` (the exact Ramsey number is 9). -/
def ramseyRecFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a ≤ 2 then b
    else if b ≤ 2 then a
    else ramseyRecFuel fuel (a - 1) b + ramseyRecFuel fuel a (b - 1)

def ramseyRec (a b : Nat) : Nat := ramseyRecFuel (a + b) a b

theorem ramsey_rec_3_4_eq_10 : ramseyRec 3 4 = 10 := by
  decide

/-- Exact integer cross-multiplied check of the scalar inequalities used in the four-colour
    Gram rank-3 obstruction:
    For each threshold `v = vn / vd` in `{s_12, s_13, s_15, s_16}` and `s_16 = 76180289 / 126180289`,
    with `m = (v + s_16) / 2`, we have `m > 0` and `(1 - m) - 3 * (s_16 - m) > 0`,
    equivalently `1 + v > 2 * s_16`. -/
theorem four_colour_gram_rank3_impossible :
    let s16n : Nat := delsarte16_cosNum
    let s16d : Nat := delsarte16_cosDen
    let checks : List (Nat × Nat) := [
      (542636486829, 1000000000000),
      (563950300360, 1000000000000),
      (delsarte15_cosNum, delsarte15_cosDen),
      (delsarte16_cosNum, delsarte16_cosDen)
    ]
    checks.all (fun (vn, vd) =>
      decide (0 < vn ∧ 2 * s16n * vd < (vd + vn) * s16d)) = true := by
  decide

/-! ### Part 5: Exact Band Geometry & Objective Arithmetic for Degree-168 Guarded Screen -/

/-- Exact integer band check against Lemma 4 (`b² ≤ a² + a*b`) and
    Musin–Tarasov (`k = 12` or `k = 13`) angular cosine threshold `1 - a²/(2 b²) < C / M`. -/
def bandValid (b : BandRec) : Bool :=
  let lhs_pos := decide (0 < b.aNum ∧ 0 < b.aDen ∧ 0 < b.bNum ∧ 0 < b.bDen)
  -- a < b  iff  aNum * bDen < bNum * aDen
  let a_lt_b := decide (b.aNum * b.bDen < b.bNum * b.aDen)
  -- b² ≤ a² + a*b  iff  (bNum*aDen)² ≤ (aNum*bDen)² + (aNum*bDen)*(bNum*aDen)
  let A := b.aNum * b.bDen
  let B := b.bNum * b.aDen
  let phi_ok := decide (B * B ≤ A * A + A * B)
  -- 1 - A²/(2 B²) < C / M  iff  M * (2 B² - A²) < C * (2 B²)
  let M : Nat := 1000000000000
  let cos_ok :=
    if b.k == 12 then
      decide (M * (2 * B * B - A * A) < 542636486829 * (2 * B * B))
    else if b.k == 13 then
      decide (M * (2 * B * B - A * A) < 563950300360 * (2 * B * B))
    else false
  lhs_pos && a_lt_b && phi_ok && cos_ok

/-- Exact sum `∑ c_i` (normalization check). -/
def sumInt (xs : List Int) : Int :=
  xs.foldl (· + ·) 0

/-- Exact weighted sum `∑ (2i + 1) * c_i` (self-energy numerator). -/
def selfNum (xs : List Int) : Int :=
  let rec go : Nat → List Int → Int → Int
    | _, [], acc => acc
    | i, v :: rest, acc => go (i + 1) rest (acc + Int.ofNat (2 * i + 1) * v)
  go 0 xs 0

/-- Exact alternating weighted sum `∑ (-1)^i * (2i + 1) * c_i` (volume-integral numerator). -/
def volNum (xs : List Int) : Int :=
  let rec go : Nat → List Int → Int → Int
    | _, [], acc => acc
    | i, v :: rest, acc =>
      let sgn : Int := if i % 2 == 0 then 1 else -1
      go (i + 1) rest (acc + sgn * Int.ofNat (2 * i + 1) * v)
  go 0 xs 0

/-- Exact rational Machin π upper bound `pi_hi = 314159265358979323846264338328 / 10^29`
    (verified to exceed `16*atan(1/5) - 4*atan(1/239)` in `referee/polynomial.py`). -/
def piHiNum : Int := 314159265358979323846264338328
def piDen : Int := 100000000000000000000000000000

/-- **Degree-168 Guarded Physical Screen (`physical_screen168.json`, 164 ordinary + 4 structured guards)**:
    1. Exact coefficient normalization: all 169 exact integers sum to `scale = 10^25`.
    2. All 164 ordinary bands satisfy Lemma 4 (`b/a ≤ φ`) and Musin–Tarasov `k ∈ {12, 13}`.
    3. Exact similarity-scaled multi-pole + guard objective arithmetic:
       `C_MB(screen168) ≤ 1448089485043 / 10^12` (using `piHiNum / piDen`). -/
theorem s168_normalized : s168_c.length = 169 ∧ sumInt s168_c = (s168_scale : Int) := by
  decide

theorem s168_all_164_bands_valid : s168_bands.length = 164 ∧ s168_bands.all bandValid = true := by
  decide

/-- Exact integer cross-multiplied verification of `referee/scaling.py`'s full formula for `screen168.json`:
    `C[s] = s * ((1 - p)*A + p*β/2 + (1 - p)*η*(b2 - β)/2)
          + π * ((1 - p)*B + 2*p/β² + 2*(1 - p)*η*(1/b2² - 1/β²)) / s² ≤ 1448089485043 / 10^12`. -/
theorem s168_scaled_objective_le_1448089485043 :
    let d : Int := s168_scale
    let al : Int := s168_alpha
    let guardSum : Nat :=
      s168_bands.foldl (fun acc b => acc + b.k * b.w) 0 +
      s168_extraGuards.foldl (fun acc kv => acc + kv.1 * kv.2) 0
    -- A = aNum / (2 * d)
    let aNum : Int := al * selfNum s168_c + (guardSum : Int)
    let aDen : Int := 2 * d
    -- B = bNum / (d * al²)
    let bNum : Int := 2 * volNum s168_c
    let bDen : Int := d * al * al
    -- Exact rational parameters:
    let pN : Int := s168_pNum; let pD : Int := s168_pDen
    let oneMinusPN : Int := pD - pN
    let beN : Int := s168_betaNum; let beD : Int := s168_betaDen
    let etN : Int := s168_etaNum; let etD : Int := s168_etaDen
    let b2N : Int := s168_b2Num; let b2D : Int := s168_b2Den
    let sN : Int := s168_scaleSNum; let sD : Int := s168_scaleSDen
    -- First term (before multiplying by s):
    -- T1 = (1-p)*A + p*β/2 + (1-p)*η*(b2 - β)/2 = c1Num / c1Den
    -- Common denom c1Den = 2 * pD * aDen * beD * etD * b2D
    let c1Den : Int := 2 * pD * aDen * beD * etD * b2D
    let c1Num : Int :=
      oneMinusPN * aNum * (2 * beD * etD * b2D) +
      pN * beN * (aDen * etD * b2D) +
      oneMinusPN * etN * (b2N * beD - beN * b2D) * aDen
    -- Second term (before multiplying by π / s²):
    -- T2 = (1-p)*B + 2*p/β² + 2*(1-p)*η*(1/b2² - 1/β²) = h1Num / h1Den
    -- Common denom h1Den = pD * bDen * beN² * etD * b2N²
    let h1Den : Int := pD * bDen * (beN * beN) * etD * (b2N * b2N)
    let h1Num : Int :=
      oneMinusPN * bNum * ((beN * beN) * etD * (b2N * b2N)) +
      2 * pN * (beD * beD) * (bDen * etD * (b2N * b2N)) +
      2 * oneMinusPN * etN * ((b2D * b2D) * (beN * beN) - (beD * beD) * (b2N * b2N)) * bDen
    -- C[s] ≤ (sN / sD) * (c1Num / c1Den) + (piHiNum / piDen) * (h1Num / h1Den) * (sD² / sN²)
    -- Multiply by common positive denominator Dtot = sD * sN² * c1Den * h1Den * piDen:
    let Dtot : Int := sD * (sN * sN) * c1Den * h1Den * piDen
    let Ntot : Int :=
      (sN * sN * sN) * c1Num * h1Den * piDen +
      (sD * sD * sD) * piHiNum * h1Num * c1Den
    let ticks : Int := 1448089485043
    let tickDen : Int := 1000000000000
    0 ≤ h1Num ∧ Ntot * tickDen ≤ ticks * Dtot := by
  decide

end Certificates
end Jellium
