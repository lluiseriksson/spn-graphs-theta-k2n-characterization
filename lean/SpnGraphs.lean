import Init

namespace SpnGraphs

-- ============================================================================
-- 1. Finite sums and core quadratic-form / SPN / Gram-DNN definitions over Int
-- ============================================================================

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_zero_fn {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]
    omega

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold sumFin
    exact Int.add_nonneg (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    dsimp only
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin
    dsimp only
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    unfold sumFin
    dsimp only
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumFin n (fun _ => 0)
    exact (sumFin_zero_fn (fun _ => rfl)).symm
  | succ k ih =>
    change sumFin k (fun i => sumFin n (fun j => f i.castSucc j)) +
        sumFin n (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) =
      sumFin n (fun j => sumFin k (fun i => f i.castSucc j) + f ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih (fun i j => f i.castSucc j), sumFin_add]

theorem sumFin_6 (f : Fin 6 → Int) :
    sumFin 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  change (((((0 + f 0) + f 1) + f 2) + f 3) + f 4) + f 5 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
  omega

theorem sumFin_7 (f : Fin 7 → Int) :
    sumFin 7 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  change ((((((0 + f 0) + f 1) + f 2) + f 3) + f 4) + f 5) + f 6 =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
  omega

def quadForm (n : Nat) (A : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => A i j * x i * x j))

def frobInner (n : Nat) (A X : Fin n → Fin n → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => A i j * X i j))

def gramMatrix (n r : Nat) (W : Fin n → Fin r → Int) (i j : Fin n) : Int :=
  sumFin r (fun c => W i c * W j c)

def IsCopositive (n : Nat) (A : Fin n → Fin n → Int) : Prop :=
  ∀ x : Fin n → Int, (∀ i, 0 ≤ x i) → 0 ≤ quadForm n A x

def IsPSD (n : Nat) (P : Fin n → Fin n → Int) : Prop :=
  ∀ x : Fin n → Int, 0 ≤ quadForm n P x

def IsEntrywiseNonneg (n : Nat) (N : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, 0 ≤ N i j

/-- Scaled (rational) SPN predicate: there exists a positive integer denominator `d > 0`,
    a PSD matrix `P`, and an entrywise nonnegative matrix `N` with `d * A = P + N`.
    This is equivalent to membership in the rational SPN cone `SPN_n(Q)`. -/
def IsRationalSPN (n : Nat) (A : Fin n → Fin n → Int) : Prop :=
  ∃ d : Int, 0 < d ∧
    ∃ P N : Fin n → Fin n → Int,
      IsPSD n P ∧ IsEntrywiseNonneg n N ∧ ∀ i j, d * A i j = P i j + N i j

theorem frobInner_add_left {n : Nat} (P N X : Fin n → Fin n → Int) :
    frobInner n (fun i j => P i j + N i j) X = frobInner n P X + frobInner n N X := by
  unfold frobInner
  have h1 : ∀ i, sumFin n (fun j => (P i j + N i j) * X i j) =
      sumFin n (fun j => P i j * X i j) + sumFin n (fun j => N i j * X i j) := by
    intro i
    have h2 : (fun j => (P i j + N i j) * X i j) =
        (fun j => P i j * X i j + N i j * X i j) := by
      funext j; exact Int.add_mul (P i j) (N i j) (X i j)
    rw [h2, sumFin_add]
  have h3 : (fun i => sumFin n (fun j => (P i j + N i j) * X i j)) =
      (fun i => sumFin n (fun j => P i j * X i j) + sumFin n (fun j => N i j * X i j)) := by
    funext i; exact h1 i
  rw [h3, sumFin_add]

theorem frobInner_scale_left {n : Nat} (d : Int) (A X : Fin n → Fin n → Int) :
    frobInner n (fun i j => d * A i j) X = d * frobInner n A X := by
  unfold frobInner
  have h1 : (fun i => sumFin n (fun j => d * A i j * X i j)) =
      (fun i => d * sumFin n (fun j => A i j * X i j)) := by
    funext i
    have h2 : (fun j => d * A i j * X i j) = (fun j => d * (A i j * X i j)) := by
      funext j; exact Int.mul_assoc d (A i j) (X i j)
    rw [h2, sumFin_mul_left]
  rw [h1, sumFin_mul_left]

theorem frobInner_nn_nonneg {n : Nat} {N X : Fin n → Fin n → Int}
    (hN : IsEntrywiseNonneg n N) (hX : IsEntrywiseNonneg n X) :
    0 ≤ frobInner n N X := by
  unfold frobInner
  apply sumFin_nonneg; intro i
  apply sumFin_nonneg; intro j
  exact Int.mul_nonneg (hN i j) (hX i j)

theorem frobInner_gram_eq_sum_quad {n r : Nat}
    (P : Fin n → Fin n → Int) (W : Fin n → Fin r → Int) :
    frobInner n P (gramMatrix n r W) =
    sumFin r (fun c => quadForm n P (fun i => W i c)) := by
  unfold frobInner gramMatrix quadForm
  have h1 : (fun i => sumFin n (fun j => P i j * sumFin r (fun c => W i c * W j c))) =
      (fun i => sumFin n (fun j => sumFin r (fun c => P i j * W i c * W j c))) := by
    funext i; congr 1; funext j
    rw [← sumFin_mul_left]
    congr 1; funext c
    exact (Int.mul_assoc (P i j) (W i c) (W j c)).symm
  rw [h1]
  have h2 : (fun i => sumFin n (fun j => sumFin r (fun c => P i j * W i c * W j c))) =
      (fun i => sumFin r (fun c => sumFin n (fun j => P i j * W i c * W j c))) := by
    funext i; exact sumFin_comm (fun j c => P i j * W i c * W j c)
  rw [h2, sumFin_comm]

theorem frobInner_psd_gram_nonneg {n r : Nat}
    {P : Fin n → Fin n → Int} (hP : IsPSD n P) (W : Fin n → Fin r → Int) :
    0 ≤ frobInner n P (gramMatrix n r W) := by
  rw [frobInner_gram_eq_sum_quad]
  apply sumFin_nonneg
  intro c
  exact hP (fun i => W i c)

/-- Master Gram-DNN duality certificate theorem:
    if `X = W W^T` is entrywise nonnegative and `<A, X> < 0`, then `A` is not rational SPN. -/
theorem not_rationalSPN_of_gram_dual {n r : Nat}
    (A : Fin n → Fin n → Int) (W : Fin n → Fin r → Int)
    (hXnn : IsEntrywiseNonneg n (gramMatrix n r W))
    (hNeg : frobInner n A (gramMatrix n r W) < 0) :
    ¬ IsRationalSPN n A := by
  rintro ⟨d, hd, P, N, hP, hN, hEq⟩
  have h1 : frobInner n (fun i j => d * A i j) (gramMatrix n r W) =
      frobInner n (fun i j => P i j + N i j) (gramMatrix n r W) := by
    unfold frobInner
    congr 1; funext i; congr 1; funext j
    dsimp only
    rw [hEq i j]
  rw [frobInner_scale_left, frobInner_add_left] at h1
  have hPSD := frobInner_psd_gram_nonneg hP W
  have hNN := frobInner_nn_nonneg hN hXnn
  have hSumNonneg : 0 ≤ frobInner n P (gramMatrix n r W) + frobInner n N (gramMatrix n r W) :=
    Int.add_nonneg hPSD hNN
  have hNegScaled : d * frobInner n A (gramMatrix n r W) < 0 := by
    have hpos : 0 < d * (- frobInner n A (gramMatrix n r W)) :=
      Int.mul_pos hd (by omega)
    rw [Int.mul_neg] at hpos
    omega
  omega

-- ============================================================================
-- 2. Constructive (choice-free) integer ring & square helper lemmas
-- ============================================================================

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← h3]
    exact Int.mul_nonneg h2 h2

theorem int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

theorem int_lin_sq (a b x y : Int) :
    (a * x + b * y) * (a * x + b * y) =
      (a * a) * (x * x) + (2 * a * b) * (x * y) + (b * b) * (y * y) := by
  have h1 : (a * x) * (a * x) = (a * a) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x a x, ← Int.mul_assoc]
  have h2 : (b * y) * (b * y) = (b * b) * (y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y b y, ← Int.mul_assoc]
  have h3 : (a * x) * (b * y) = (a * b) * (x * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm x b y, ← Int.mul_assoc]
  have h4 : (b * y) * (a * x) = (a * b) * (x * y) := by
    rw [Int.mul_comm (b * y) (a * x), h3]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4, Int.mul_assoc 2, Int.two_mul, Int.add_mul]
  omega

theorem int_lin_sub_sq (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y) =
      (a * a) * (x * x) - (2 * a * b) * (x * y) + (b * b) * (y * y) := by
  have h := int_lin_sq a (-b) x y
  have h1 : a * x + -b * y = a * x - b * y := by rw [Int.neg_mul]; omega
  have h2 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
  have h3 : 2 * a * (-b) * (x * y) = -((2 * a * b) * (x * y)) := by
    rw [Int.mul_neg, Int.neg_mul]
  rw [h1, h2, h3] at h
  omega

theorem int_lin_prod (a b c d x y : Int) :
    (a * x + b * y) * (c * x + d * y) =
      (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by
  have h1 : (a * x) * (c * x) = (a * c) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x c x, ← Int.mul_assoc]
  have h2 : (a * x) * (d * y) = (a * d) * (x * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm x d y, ← Int.mul_assoc]
  have h3 : (b * y) * (c * x) = (b * c) * (x * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y c x, Int.mul_comm y x, ← Int.mul_assoc]
  have h4 : (b * y) * (d * y) = (b * d) * (y * y) := by
    rw [Int.mul_assoc, Int.mul_left_comm y d y, ← Int.mul_assoc]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4, Int.add_mul (a * d) (b * c)]
  omega

theorem apex_lower_bound_nonpos (w L : Int) (hw : 0 ≤ w) (hL : L ≤ 0) :
    0 ≤ (400 * w) * (400 * w) - 800 * L * w := by
  have h1 : 0 ≤ (400 * w) * (400 * w) := sq_nonneg_int (400 * w)
  have h2 : 0 ≤ (-L) * w := Int.mul_nonneg (by omega) hw
  have h4 : 0 ≤ 800 * ((-L) * w) := Int.mul_nonneg (by decide) h2
  have h3 : (400 * w) * (400 * w) - 800 * L * w =
      (400 * w) * (400 * w) + 800 * ((-L) * w) := by
    rw [Int.neg_mul, Int.mul_neg, Int.mul_assoc 800 L w]
    omega
  rw [h3]
  exact Int.add_nonneg h1 h4

theorem apex_lower_bound_general (w L : Int) :
    -(L * L) ≤ (400 * w) * (400 * w) - 800 * L * w := by
  have h1 : 0 ≤ (400 * w - L) * (400 * w - L) := sq_nonneg_int (400 * w - L)
  have h2 : (400 * w - L) * (400 * w - L) =
      (400 * w) * (400 * w) - 2 * (400 * w * L) + L * L := int_sub_sq (400 * w) L
  have h3 : 2 * (400 * w * L) = 800 * L * w := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_right_comm (2 * 400) w L]
    rfl
  omega

-- ============================================================================
-- 3. Explicit 6x6 integer matrix M_int on T_6 and its rank-3 Gram dual W6
-- ============================================================================

def M_int : Fin 6 → Fin 6 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 400
  | ⟨0, _⟩, ⟨1, _⟩ => -361
  | ⟨0, _⟩, ⟨2, _⟩ => -384
  | ⟨0, _⟩, ⟨3, _⟩ => -112
  | ⟨0, _⟩, ⟨4, _⟩ => 400
  | ⟨0, _⟩, ⟨5, _⟩ => 300
  | ⟨1, _⟩, ⟨0, _⟩ => -361
  | ⟨1, _⟩, ⟨1, _⟩ => 400
  | ⟨1, _⟩, ⟨2, _⟩ => 300
  | ⟨1, _⟩, ⟨3, _⟩ => 400
  | ⟨1, _⟩, ⟨4, _⟩ => -112
  | ⟨1, _⟩, ⟨5, _⟩ => -384
  | ⟨2, _⟩, ⟨0, _⟩ => -384
  | ⟨2, _⟩, ⟨1, _⟩ => 300
  | ⟨2, _⟩, ⟨2, _⟩ => 400
  | ⟨3, _⟩, ⟨0, _⟩ => -112
  | ⟨3, _⟩, ⟨1, _⟩ => 400
  | ⟨3, _⟩, ⟨3, _⟩ => 400
  | ⟨4, _⟩, ⟨0, _⟩ => 400
  | ⟨4, _⟩, ⟨1, _⟩ => -112
  | ⟨4, _⟩, ⟨4, _⟩ => 400
  | ⟨5, _⟩, ⟨0, _⟩ => 300
  | ⟨5, _⟩, ⟨1, _⟩ => -384
  | ⟨5, _⟩, ⟨5, _⟩ => 400
  | _, _ => 0

def W6 : Fin 6 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 57 | ⟨0, _⟩, ⟨1, _⟩ => 36  | ⟨0, _⟩, ⟨2, _⟩ => 6
  | ⟨1, _⟩, ⟨0, _⟩ => 57 | ⟨1, _⟩, ⟨1, _⟩ => -36 | ⟨1, _⟩, ⟨2, _⟩ => 6
  | ⟨2, _⟩, ⟨0, _⟩ => 36 | ⟨2, _⟩, ⟨1, _⟩ => 37  | ⟨2, _⟩, ⟨2, _⟩ => -9
  | ⟨3, _⟩, ⟨0, _⟩ => 6  | ⟨3, _⟩, ⟨1, _⟩ => 8   | ⟨3, _⟩, ⟨2, _⟩ => -9
  | ⟨4, _⟩, ⟨0, _⟩ => 6  | ⟨4, _⟩, ⟨1, _⟩ => -8  | ⟨4, _⟩, ⟨2, _⟩ => -9
  | ⟨5, _⟩, ⟨0, _⟩ => 36 | ⟨5, _⟩, ⟨1, _⟩ => -37 | ⟨5, _⟩, ⟨2, _⟩ => -9

theorem M_int_symm : ∀ i j : Fin 6, M_int i j = M_int j i := by decide

theorem M_int_graph_T6 :
    ∀ i j : Fin 6, i ≠ j →
      (M_int i j ≠ 0 ↔ (i.val < 2 ∨ j.val < 2)) := by decide

theorem M_int_quad_expand (x : Fin 6 → Int) :
    400 * quadForm 6 M_int x =
      160000 * (x 0 * x 0) - 288800 * (x 0 * x 1) + 160000 * (x 1 * x 1) +
      ((400 * x 2) * (400 * x 2) - 800 * (384 * x 0 - 300 * x 1) * x 2) +
      ((400 * x 3) * (400 * x 3) - 800 * (112 * x 0 - 400 * x 1) * x 3) +
      ((400 * x 4) * (400 * x 4) - 800 * (-400 * x 0 + 112 * x 1) * x 4) +
      ((400 * x 5) * (400 * x 5) - 800 * (-300 * x 0 + 384 * x 1) * x 5) := by
  unfold quadForm
  rw [sumFin_6]
  simp only [sumFin_6]
  have hM :
      M_int 0 0 = 400 ∧ M_int 0 1 = -361 ∧ M_int 0 2 = -384 ∧ M_int 0 3 = -112 ∧
      M_int 0 4 = 400 ∧ M_int 0 5 = 300 ∧
      M_int 1 0 = -361 ∧ M_int 1 1 = 400 ∧ M_int 1 2 = 300 ∧ M_int 1 3 = 400 ∧
      M_int 1 4 = -112 ∧ M_int 1 5 = -384 ∧
      M_int 2 0 = -384 ∧ M_int 2 1 = 300 ∧ M_int 2 2 = 400 ∧ M_int 2 3 = 0 ∧
      M_int 2 4 = 0 ∧ M_int 2 5 = 0 ∧
      M_int 3 0 = -112 ∧ M_int 3 1 = 400 ∧ M_int 3 2 = 0 ∧ M_int 3 3 = 400 ∧
      M_int 3 4 = 0 ∧ M_int 3 5 = 0 ∧
      M_int 4 0 = 400 ∧ M_int 4 1 = -112 ∧ M_int 4 2 = 0 ∧ M_int 4 3 = 0 ∧
      M_int 4 4 = 400 ∧ M_int 4 5 = 0 ∧
      M_int 5 0 = 300 ∧ M_int 5 1 = -384 ∧ M_int 5 2 = 0 ∧ M_int 5 3 = 0 ∧
      M_int 5 4 = 0 ∧ M_int 5 5 = 400 := by decide
  rcases hM with ⟨h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15,
    h20, h21, h22, h23, h24, h25, h30, h31, h32, h33, h34, h35,
    h40, h41, h42, h43, h44, h45, h50, h51, h52, h53, h54, h55⟩
  rw [h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15,
      h20, h21, h22, h23, h24, h25, h30, h31, h32, h33, h34, h35,
      h40, h41, h42, h43, h44, h45, h50, h51, h52, h53, h54, h55]
  have hc10 : x 1 * x 0 = x 0 * x 1 := Int.mul_comm _ _
  have hc20 : x 2 * x 0 = x 0 * x 2 := Int.mul_comm _ _
  have hc21 : x 2 * x 1 = x 1 * x 2 := Int.mul_comm _ _
  have hc30 : x 3 * x 0 = x 0 * x 3 := Int.mul_comm _ _
  have hc31 : x 3 * x 1 = x 1 * x 3 := Int.mul_comm _ _
  have hc40 : x 4 * x 0 = x 0 * x 4 := Int.mul_comm _ _
  have hc41 : x 4 * x 1 = x 1 * x 4 := Int.mul_comm _ _
  have hc50 : x 5 * x 0 = x 0 * x 5 := Int.mul_comm _ _
  have hc51 : x 5 * x 1 = x 1 * x 5 := Int.mul_comm _ _
  simp only [Int.zero_mul, Int.add_zero, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg]
  have hsq : ∀ (a : Int), (400 * a) * (400 * a) = 160000 * (a * a) := by
    intro a; rw [Int.mul_assoc, Int.mul_left_comm a 400 a, ← Int.mul_assoc]; rfl
  simp only [hsq, Int.mul_assoc]
  rw [hc10, hc20, hc21, hc30, hc31, hc40, hc41, hc50, hc51]
  omega

theorem M_int_copositive_ordered (x : Fin 6 → Int)
    (hx : ∀ i, 0 ≤ x i) (hord : x 1 ≤ x 0) :
    0 ≤ quadForm 6 M_int x := by
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx3 : 0 ≤ x 3 := hx 3
  have hx4 : 0 ≤ x 4 := hx 4
  have hx5 : 0 ≤ x 5 := hx 5
  have hExp := M_int_quad_expand x
  have hA1 := apex_lower_bound_general (x 2) (384 * x 0 - 300 * x 1)
  have hL3 : -400 * x 0 + 112 * x 1 ≤ 0 := by omega
  have hA3 := apex_lower_bound_nonpos (x 4) (-400 * x 0 + 112 * x 1) hx4 hL3
  have hL1sq := int_lin_sub_sq 384 300 (x 0) (x 1)
  rcases Int.le_total (25 * x 1) (7 * x 0) with hc1 | hc1
  · -- Cone I: 0 <= 25*x1 <= 7*x0
    have hA2 := apex_lower_bound_general (x 3) (112 * x 0 - 400 * x 1)
    have hL4 : -300 * x 0 + 384 * x 1 ≤ 0 := by omega
    have hA4 := apex_lower_bound_nonpos (x 5) (-300 * x 0 + 384 * x 1) hx5 hL4
    have hL2sq := int_lin_sub_sq 112 400 (x 0) (x 1)
    have hRem : 0 ≤ 1200 * x 1 * (5 * x 0 + 3 * (7 * x 0 - 25 * x 1)) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hx1) (by omega)
    have hRemExp : 1200 * x 1 * (5 * x 0 + 3 * (7 * x 0 - 25 * x 1)) =
        31200 * (x 0 * x 1) - 90000 * (x 1 * x 1) := by
      have hsub : 5 * x 0 + 3 * (7 * x 0 - 25 * x 1) = 26 * x 0 - 75 * x 1 := by omega
      rw [hsub, Int.mul_sub]
      have ha : 1200 * x 1 * (26 * x 0) = 31200 * (x 0 * x 1) := by
        rw [Int.mul_assoc, Int.mul_left_comm (x 1) 26 (x 0), ← Int.mul_assoc, Int.mul_comm (x 1) (x 0)]
        rfl
      have hb : 1200 * x 1 * (75 * x 1) = 90000 * (x 1 * x 1) := by
        rw [Int.mul_assoc, Int.mul_left_comm (x 1) 75 (x 1), ← Int.mul_assoc]
        rfl
      rw [ha, hb]
    omega
  · rcases Int.le_total (32 * x 1) (25 * x 0) with hc2 | hc2
    · -- Cone II: 7*x0 <= 25*x1 and 32*x1 <= 25*x0
      have hL2 : 112 * x 0 - 400 * x 1 ≤ 0 := by omega
      have hA2 := apex_lower_bound_nonpos (x 3) (112 * x 0 - 400 * x 1) hx3 hL2
      have hL4 : -300 * x 0 + 384 * x 1 ≤ 0 := by omega
      have hA4 := apex_lower_bound_nonpos (x 5) (-300 * x 0 + 384 * x 1) hx5 hL4
      have hSq1 : 0 ≤ (784 * x 0 - 1825 * x 1) * (784 * x 0 - 1825 * x 1) :=
        sq_nonneg_int (784 * x 0 - 1825 * x 1)
      have hSq2 : 0 ≤ 99375 * (x 1 * x 1) := Int.mul_nonneg (by decide) (sq_nonneg_int (x 1))
      have hSq1Exp := int_lin_sub_sq 784 1825 (x 0) (x 1)
      omega
    · -- Cone III: 25*x0 <= 32*x1 <= 32*x0
      have hL2 : 112 * x 0 - 400 * x 1 ≤ 0 := by omega
      have hA2 := apex_lower_bound_nonpos (x 3) (112 * x 0 - 400 * x 1) hx3 hL2
      have hA4 := apex_lower_bound_general (x 5) (-300 * x 0 + 384 * x 1)
      have hL4sq := int_lin_sq (-300) 384 (x 0) (x 1)
      let p := -25 * x 0 + 32 * x 1
      let q := 1 * x 0 + (-1) * x 1
      have hp : 0 ≤ p := by omega
      have hq : 0 ≤ q := by omega
      have hT1 : 0 ≤ 17088 * (p * p) := Int.mul_nonneg (by decide) (sq_nonneg_int p)
      have hT2 : 0 ≤ 974016 * (p * q) := Int.mul_nonneg (by decide) (Int.mul_nonneg hp hq)
      have hT3 : 0 ≤ 9875056 * (q * q) := Int.mul_nonneg (by decide) (sq_nonneg_int q)
      have hpp : p * p = 625 * (x 0 * x 0) - 1600 * (x 0 * x 1) + 1024 * (x 1 * x 1) := by
        dsimp only [p]; have h := int_lin_sq (-25) 32 (x 0) (x 1); omega
      have hpq : p * q = -25 * (x 0 * x 0) + 57 * (x 0 * x 1) - 32 * (x 1 * x 1) := by
        dsimp only [p, q]; have h := int_lin_prod (-25) 32 1 (-1) (x 0) (x 1); omega
      have hqq : q * q = 1 * (x 0 * x 0) - 2 * (x 0 * x 1) + 1 * (x 1 * x 1) := by
        dsimp only [q]; have h := int_lin_sq 1 (-1) (x 0) (x 1); omega
      omega

def tauVec6 (x : Fin 6 → Int) : Fin 6 → Int
  | ⟨0, _⟩ => x 1
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => x 5
  | ⟨3, _⟩ => x 4
  | ⟨4, _⟩ => x 3
  | ⟨5, _⟩ => x 2

theorem M_int_quad_tau (x : Fin 6 → Int) :
    quadForm 6 M_int (tauVec6 x) = quadForm 6 M_int x := by
  have h1 := M_int_quad_expand (tauVec6 x)
  have h2 := M_int_quad_expand x
  have ht0 : tauVec6 x 0 = x 1 := rfl
  have ht1 : tauVec6 x 1 = x 0 := rfl
  have ht2 : tauVec6 x 2 = x 5 := rfl
  have ht3 : tauVec6 x 3 = x 4 := rfl
  have ht4 : tauVec6 x 4 = x 3 := rfl
  have ht5 : tauVec6 x 5 = x 2 := rfl
  rw [ht0, ht1, ht2, ht3, ht4, ht5] at h1
  have hc01 : x 1 * x 0 = x 0 * x 1 := Int.mul_comm _ _
  have hL1 : 384 * x 1 - 300 * x 0 = -300 * x 0 + 384 * x 1 := by omega
  have hL2 : 112 * x 1 - 400 * x 0 = -400 * x 0 + 112 * x 1 := by omega
  have hL3 : -400 * x 1 + 112 * x 0 = 112 * x 0 - 400 * x 1 := by omega
  have hL4 : -300 * x 1 + 384 * x 0 = 384 * x 0 - 300 * x 1 := by omega
  rw [hc01, hL1, hL2, hL3, hL4] at h1
  omega

theorem M_int_copositive : IsCopositive 6 M_int := by
  intro x hx
  rcases Int.le_total (x 1) (x 0) with h | h
  · exact M_int_copositive_ordered x hx h
  · rw [← M_int_quad_tau x]
    apply M_int_copositive_ordered (tauVec6 x)
    · intro i
      match i with
      | ⟨0, _⟩ => exact hx 1
      | ⟨1, _⟩ => exact hx 0
      | ⟨2, _⟩ => exact hx 5
      | ⟨3, _⟩ => exact hx 4
      | ⟨4, _⟩ => exact hx 3
      | ⟨5, _⟩ => exact hx 2
    · exact h

theorem X6_nonneg : IsEntrywiseNonneg 6 (gramMatrix 6 3 W6) := by
  unfold IsEntrywiseNonneg
  decide

theorem M_int_frob_X6 : frobInner 6 M_int (gramMatrix 6 3 W6) = -3386 := by decide

theorem M_int_not_SPN : ¬ IsRationalSPN 6 M_int :=
  not_rationalSPN_of_gram_dual M_int W6 X6_nonneg (by rw [M_int_frob_X6]; decide)

-- ============================================================================
-- 4. Explicit 7x7 integer matrix A_int on K_{2,5} and its rank-3 Gram dual W7
-- ============================================================================

def A_int : Fin 7 → Fin 7 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 761
  | ⟨0, _⟩, ⟨2, _⟩ => -384
  | ⟨0, _⟩, ⟨3, _⟩ => -112
  | ⟨0, _⟩, ⟨4, _⟩ => 400
  | ⟨0, _⟩, ⟨5, _⟩ => 300
  | ⟨0, _⟩, ⟨6, _⟩ => -380
  | ⟨1, _⟩, ⟨1, _⟩ => 761
  | ⟨1, _⟩, ⟨2, _⟩ => 300
  | ⟨1, _⟩, ⟨3, _⟩ => 400
  | ⟨1, _⟩, ⟨4, _⟩ => -112
  | ⟨1, _⟩, ⟨5, _⟩ => -384
  | ⟨1, _⟩, ⟨6, _⟩ => -380
  | ⟨2, _⟩, ⟨0, _⟩ => -384
  | ⟨2, _⟩, ⟨1, _⟩ => 300
  | ⟨2, _⟩, ⟨2, _⟩ => 400
  | ⟨3, _⟩, ⟨0, _⟩ => -112
  | ⟨3, _⟩, ⟨1, _⟩ => 400
  | ⟨3, _⟩, ⟨3, _⟩ => 400
  | ⟨4, _⟩, ⟨0, _⟩ => 400
  | ⟨4, _⟩, ⟨1, _⟩ => -112
  | ⟨4, _⟩, ⟨4, _⟩ => 400
  | ⟨5, _⟩, ⟨0, _⟩ => 300
  | ⟨5, _⟩, ⟨1, _⟩ => -384
  | ⟨5, _⟩, ⟨5, _⟩ => 400
  | ⟨6, _⟩, ⟨0, _⟩ => -380
  | ⟨6, _⟩, ⟨1, _⟩ => -380
  | ⟨6, _⟩, ⟨6, _⟩ => 400
  | _, _ => 0

def W7 : Fin 7 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 570  | ⟨0, _⟩, ⟨1, _⟩ => 360  | ⟨0, _⟩, ⟨2, _⟩ => 60
  | ⟨1, _⟩, ⟨0, _⟩ => 570  | ⟨1, _⟩, ⟨1, _⟩ => -360 | ⟨1, _⟩, ⟨2, _⟩ => 60
  | ⟨2, _⟩, ⟨0, _⟩ => 360  | ⟨2, _⟩, ⟨1, _⟩ => 370  | ⟨2, _⟩, ⟨2, _⟩ => -90
  | ⟨3, _⟩, ⟨0, _⟩ => 60   | ⟨3, _⟩, ⟨1, _⟩ => 80   | ⟨3, _⟩, ⟨2, _⟩ => -90
  | ⟨4, _⟩, ⟨0, _⟩ => 60   | ⟨4, _⟩, ⟨1, _⟩ => -80  | ⟨4, _⟩, ⟨2, _⟩ => -90
  | ⟨5, _⟩, ⟨0, _⟩ => 360  | ⟨5, _⟩, ⟨1, _⟩ => -370 | ⟨5, _⟩, ⟨2, _⟩ => -90
  | ⟨6, _⟩, ⟨0, _⟩ => 1083 | ⟨6, _⟩, ⟨1, _⟩ => 0    | ⟨6, _⟩, ⟨2, _⟩ => 114

theorem A_int_symm : ∀ i j : Fin 7, A_int i j = A_int j i := by decide

theorem A_int_graph_K25 :
    ∀ i j : Fin 7, i ≠ j →
      (A_int i j ≠ 0 ↔ ((i.val < 2 ∧ 2 ≤ j.val) ∨ (2 ≤ i.val ∧ j.val < 2))) := by decide

theorem quadForm_rank1 (n : Nat) (c : Int) (v x : Fin n → Int) :
    quadForm n (fun i j => c * v i * v j) x =
      c * (sumFin n (fun i => v i * x i) * sumFin n (fun i => v i * x i)) := by
  unfold quadForm
  have h1 : ∀ i, sumFin n (fun j => c * v i * v j * x i * x j) =
      c * (v i * x i) * sumFin n (fun j => v j * x j) := by
    intro i
    rw [← sumFin_mul_left]
    congr 1; funext j
    rw [Int.mul_assoc (c * v i) (v j) (x i), Int.mul_comm (v j) (x i),
        ← Int.mul_assoc (c * v i) (x i) (v j), Int.mul_assoc c (v i) (x i),
        Int.mul_assoc (c * (v i * x i)) (v j) (x j)]
  have h2 : (fun i => sumFin n (fun j => c * v i * v j * x i * x j)) =
      (fun i => c * (v i * x i) * sumFin n (fun j => v j * x j)) := by
    funext i; exact h1 i
  rw [h2, sumFin_mul_right, sumFin_mul_left, Int.mul_assoc]

theorem quadForm_add (n : Nat) (A B : Fin n → Fin n → Int) (x : Fin n → Int) :
    quadForm n (fun i j => A i j + B i j) x = quadForm n A x + quadForm n B x := by
  unfold quadForm
  have h1 : (fun i => sumFin n (fun j => (A i j + B i j) * x i * x j)) =
      (fun i => sumFin n (fun j => A i j * x i * x j) + sumFin n (fun j => B i j * x i * x j)) := by
    funext i
    rw [← sumFin_add]
    congr 1; funext j
    rw [Int.add_mul, Int.add_mul]
  rw [h1, sumFin_add]

def padZeroMat (n : Nat) (A : Fin n → Fin n → Int) (i j : Fin (n + 1)) : Int :=
  if h : i.val < n ∧ j.val < n then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

theorem quadForm_padZero (n : Nat) (A : Fin n → Fin n → Int) (x : Fin (n + 1) → Int) :
    quadForm (n + 1) (padZeroMat n A) x = quadForm n A (fun i => x i.castSucc) := by
  unfold quadForm
  change sumFin n (fun i =>
      sumFin n (fun j => padZeroMat n A i.castSucc j.castSucc * x i.castSucc * x j.castSucc) +
      padZeroMat n A i.castSucc ⟨n, Nat.lt_succ_self n⟩ * x i.castSucc * x ⟨n, Nat.lt_succ_self n⟩) +
    (sumFin n (fun j => padZeroMat n A ⟨n, Nat.lt_succ_self n⟩ j.castSucc * x ⟨n, Nat.lt_succ_self n⟩ * x j.castSucc) +
      padZeroMat n A ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ * x ⟨n, Nat.lt_succ_self n⟩ * x ⟨n, Nat.lt_succ_self n⟩) =
    sumFin n (fun i => sumFin n (fun j => A i j * x i.castSucc * x j.castSucc))
  have hLast : sumFin n (fun j =>
      padZeroMat n A ⟨n, Nat.lt_succ_self n⟩ j.castSucc * x ⟨n, Nat.lt_succ_self n⟩ * x j.castSucc) = 0 := by
    apply sumFin_zero_fn
    intro j
    simp [padZeroMat]
  have hCorner : padZeroMat n A ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ *
      x ⟨n, Nat.lt_succ_self n⟩ * x ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    simp [padZeroMat]
  rw [hLast, hCorner]
  have hMain : sumFin n (fun i =>
      sumFin n (fun j => padZeroMat n A i.castSucc j.castSucc * x i.castSucc * x j.castSucc) +
      padZeroMat n A i.castSucc ⟨n, Nat.lt_succ_self n⟩ * x i.castSucc * x ⟨n, Nat.lt_succ_self n⟩) =
      sumFin n (fun i => sumFin n (fun j => A i j * x i.castSucc * x j.castSucc)) := by
    congr 1; funext i
    have hEnd : padZeroMat n A i.castSucc ⟨n, Nat.lt_succ_self n⟩ *
        x i.castSucc * x ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      simp [padZeroMat]
    rw [hEnd, Int.add_zero]
    congr 1; funext j
    simp [padZeroMat]
  rw [hMain]
  omega

def vLiftK25 : Fin 7 → Int
  | ⟨0, _⟩ => -19
  | ⟨1, _⟩ => -19
  | ⟨6, _⟩ => 20
  | _ => 0

theorem A_int_eq_lift : ∀ i j : Fin 7,
    A_int i j = padZeroMat 6 M_int i j + 1 * vLiftK25 i * vLiftK25 j := by decide

theorem A_int_quad_split (x : Fin 7 → Int) :
    quadForm 7 A_int x =
      quadForm 6 M_int (fun i => x i.castSucc) +
      (20 * x 6 - 19 * (x 0 + x 1)) * (20 * x 6 - 19 * (x 0 + x 1)) := by
  have hEq : A_int = (fun i j => padZeroMat 6 M_int i j + 1 * vLiftK25 i * vLiftK25 j) := by
    funext i j; exact A_int_eq_lift i j
  rw [hEq, quadForm_add, quadForm_padZero, quadForm_rank1 7 1 vLiftK25 x, Int.one_mul]
  have hLin : sumFin 7 (fun i => vLiftK25 i * x i) = 20 * x 6 - 19 * (x 0 + x 1) := by
    rw [sumFin_7]
    have hv : vLiftK25 0 = -19 ∧ vLiftK25 1 = -19 ∧ vLiftK25 2 = 0 ∧
              vLiftK25 3 = 0 ∧ vLiftK25 4 = 0 ∧ vLiftK25 5 = 0 ∧ vLiftK25 6 = 20 := by decide
    rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    rw [h0, h1, h2, h3, h4, h5, h6]
    omega
  rw [hLin]

theorem A_int_copositive : IsCopositive 7 A_int := by
  intro x hx
  rw [A_int_quad_split]
  have h1 : 0 ≤ quadForm 6 M_int (fun i => x i.castSucc) :=
    M_int_copositive (fun i => x i.castSucc) (fun i => hx i.castSucc)
  have h2 : 0 ≤ (20 * x 6 - 19 * (x 0 + x 1)) * (20 * x 6 - 19 * (x 0 + x 1)) :=
    sq_nonneg_int _
  exact Int.add_nonneg h1 h2

theorem X7_nonneg : IsEntrywiseNonneg 7 (gramMatrix 7 3 W7) := by
  unfold IsEntrywiseNonneg
  decide

theorem A_int_frob_X7 : frobInner 7 A_int (gramMatrix 7 3 W7) = -338600 := by decide

theorem A_int_not_SPN : ¬ IsRationalSPN 7 A_int :=
  not_rationalSPN_of_gram_dual A_int W7 X7_nonneg (by rw [A_int_frob_X7]; decide)

-- ============================================================================
-- 5. All-order abstract Rank-1 Negative-Edge Subdivision Theorem over Int
-- ============================================================================

def subdivVec (n : Nat) (u v : Fin n) (i : Fin (n + 1)) : Int :=
  if i.val = n then 1
  else if i.val = u.val ∨ i.val = v.val then -1
  else 0

def subdivMat (n : Nat) (A : Fin n → Fin n → Int) (u v : Fin n) (c : Int)
    (i j : Fin (n + 1)) : Int :=
  padZeroMat n A i j + c * subdivVec n u v i * subdivVec n u v j

def subdivGram (n r : Nat) (W : Fin n → Fin r → Int) (u v : Fin n)
    (i : Fin (n + 1)) (col : Fin r) : Int :=
  if h : i.val < n then W ⟨i.val, h⟩ col else W u col + W v col

/-- All-order negative-edge subdivision preserves copositivity over Int. -/
theorem rank1_negative_edge_subdivision_copositive
    (n : Nat) (A : Fin n → Fin n → Int) (u v : Fin n) (c : Int)
    (hc : 0 ≤ c) (hCop : IsCopositive n A) :
    IsCopositive (n + 1) (subdivMat n A u v c) := by
  intro x hx
  unfold subdivMat
  rw [quadForm_add, quadForm_padZero, quadForm_rank1 (n + 1) c (subdivVec n u v) x]
  have h1 : 0 ≤ quadForm n A (fun i => x i.castSucc) := hCop _ (fun i => hx i.castSucc)
  have h2 : 0 ≤ c * (sumFin (n + 1) (fun i => subdivVec n u v i * x i) *
      sumFin (n + 1) (fun i => subdivVec n u v i * x i)) :=
    Int.mul_nonneg hc (sq_nonneg_int _)
  exact Int.add_nonneg h1 h2

theorem sumFin_delta (k : Nat) (f : Fin k → Int) (a : Fin k) :
    sumFin k (fun i => if i = a then f i else 0) = f a := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ m ihm =>
    change sumFin m (fun i => if i.castSucc = a then f i.castSucc else 0) +
        (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = a then f ⟨m, Nat.lt_succ_self m⟩ else 0) = f a
    cases h : decide (a.val = m) with
    | true =>
      have ha : a.val = m := of_decide_eq_true h
      have haEq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ha
      have hZero : sumFin m (fun i => if i.castSucc = a then f i.castSucc else 0) = 0 := by
        apply sumFin_zero_fn
        intro i
        have hne : i.castSucc ≠ a := by
          intro heq
          have hv : i.val = a.val := congrArg Fin.val heq
          have hlt := i.isLt
          omega
        simp [hne]
      rw [hZero, haEq]
      simp
    | false =>
      have ha : a.val ≠ m := of_decide_eq_false h
      have haLt : a.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) ha
      let a' : Fin m := ⟨a.val, haLt⟩
      have haEq : a = a'.castSucc := Fin.ext rfl
      have hEnd : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = a
          then f ⟨m, Nat.lt_succ_self m⟩ else 0) = 0 := by
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a := by
          intro heq; exact ha (congrArg Fin.val heq).symm
        simp [hne]
      rw [hEnd, Int.add_zero]
      have hBody : (fun i : Fin m => if i.castSucc = a then f i.castSucc else 0) =
          (fun i : Fin m => if i = a' then f i.castSucc else 0) := by
        funext i
        have hiff : (i.castSucc = a) ↔ (i = a') := by
          constructor
          · intro h'
            apply Fin.ext
            have hv : i.castSucc.val = a.val := congrArg (fun z : Fin (m + 1) => z.val) h'
            exact hv
          · intro h'; rw [haEq, h']
        simp [hiff]
      rw [hBody, ihm (fun i => f i.castSucc) a', haEq]

theorem sumFin_subdivVec_cancel (n : Nat) (u v : Fin n) (huv : u ≠ v)
    (y : Fin n → Int) :
    sumFin (n + 1) (fun i =>
      subdivVec n u v i * (if h : i.val < n then y ⟨i.val, h⟩ else y u + y v)) = 0 := by
  change sumFin n (fun i =>
      subdivVec n u v i.castSucc *
        (if h : i.castSucc.val < n then y ⟨i.castSucc.val, h⟩ else y u + y v)) +
    subdivVec n u v ⟨n, Nat.lt_succ_self n⟩ *
      (if h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n then y ⟨n, h⟩ else y u + y v) = 0
  have hLast : subdivVec n u v ⟨n, Nat.lt_succ_self n⟩ *
      (if h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n
       then y ⟨n, h⟩ else y u + y v) = y u + y v := by
    simp [subdivVec]
  rw [hLast]
  have hSplit : sumFin n (fun i =>
      subdivVec n u v i.castSucc *
        (if h : i.castSucc.val < n then y ⟨i.castSucc.val, h⟩ else y u + y v)) =
      sumFin n (fun i => (if i = u then -y i else 0) + (if i = v then -y i else 0)) := by
    congr 1; funext i
    have hi : i.castSucc.val < n := i.isLt
    have hne : i.castSucc.val ≠ n := Nat.ne_of_lt hi
    simp only [subdivVec, hi, hne, ↓reduceIte]
    cases hu : decide (i = u) with
    | true =>
      have hiu : i = u := of_decide_eq_true hu
      subst hiu
      simp [huv]
    | false =>
      have hiu : i ≠ u := of_decide_eq_false hu
      cases hv : decide (i = v) with
      | true =>
        have hiv : i = v := of_decide_eq_true hv
        subst hiv
        simp [hiu]
      | false =>
        have hiv : i ≠ v := of_decide_eq_false hv
        have h1 : i.val ≠ u.val := fun h => hiu (Fin.ext h)
        have h2 : i.val ≠ v.val := fun h => hiv (Fin.ext h)
        simp [hiu, hiv, h1, h2]
  rw [hSplit, sumFin_add, sumFin_delta n (fun i => -y i) u, sumFin_delta n (fun i => -y i) v]
  omega

/-- All-order negative-edge subdivision preserves Gram-DNN non-SPN certificates identically. -/
theorem rank1_negative_edge_subdivision_dual_eq
    (n r : Nat) (A : Fin n → Fin n → Int) (W : Fin n → Fin r → Int)
    (u v : Fin n) (huv : u ≠ v) (c : Int) :
    frobInner (n + 1) (subdivMat n A u v c) (gramMatrix (n + 1) r (subdivGram n r W u v)) =
    frobInner n A (gramMatrix n r W) := by
  rw [frobInner_gram_eq_sum_quad, frobInner_gram_eq_sum_quad]
  congr 1; funext col
  unfold subdivMat
  rw [quadForm_add, quadForm_padZero,
      quadForm_rank1 (n + 1) c (subdivVec n u v) (fun i => subdivGram n r W u v i col)]
  have hCancel := sumFin_subdivVec_cancel n u v huv (fun i => W i col)
  have hSub : (fun i : Fin (n + 1) => subdivVec n u v i * subdivGram n r W u v i col) =
      (fun i : Fin (n + 1) =>
        subdivVec n u v i * (if h : i.val < n then W ⟨i.val, h⟩ col else W u col + W v col)) := by
    funext i; rfl
  rw [hSub, hCancel]
  have hCast : (fun i : Fin n => subdivGram n r W u v i.castSucc col) = (fun i => W i col) := by
    funext i; simp [subdivGram, i.isLt]
  rw [hCast]
  omega

theorem subdivGram_nonneg (n r : Nat) (W : Fin n → Fin r → Int) (u v : Fin n)
    (hX : IsEntrywiseNonneg n (gramMatrix n r W)) :
    IsEntrywiseNonneg (n + 1) (gramMatrix (n + 1) r (subdivGram n r W u v)) := by
  intro i j
  unfold gramMatrix subdivGram
  cases hbi : decide (i.val < n) <;> cases hbj : decide (j.val < n)
  · have hi : ¬ i.val < n := of_decide_eq_false hbi
    have hj : ¬ j.val < n := of_decide_eq_false hbj
    simp only [hi, hj, ↓reduceDIte]
    have hEq : (fun c => (W u c + W v c) * (W u c + W v c)) =
        (fun c => (W u c * W u c + W u c * W v c) + (W v c * W u c + W v c * W v c)) := by
      funext c; rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [hEq, sumFin_add, sumFin_add, sumFin_add]
    exact Int.add_nonneg
      (Int.add_nonneg (hX u u) (hX u v))
      (Int.add_nonneg (hX v u) (hX v v))
  · have hi : ¬ i.val < n := of_decide_eq_false hbi
    have hj : j.val < n := of_decide_eq_true hbj
    simp only [hi, hj, ↓reduceDIte]
    have hEq : (fun c => (W u c + W v c) * W ⟨j.val, hj⟩ c) =
        (fun c => W u c * W ⟨j.val, hj⟩ c + W v c * W ⟨j.val, hj⟩ c) := by
      funext c; exact Int.add_mul _ _ _
    rw [hEq, sumFin_add]
    exact Int.add_nonneg (hX u ⟨j.val, hj⟩) (hX v ⟨j.val, hj⟩)
  · have hi : i.val < n := of_decide_eq_true hbi
    have hj : ¬ j.val < n := of_decide_eq_false hbj
    simp only [hi, hj, ↓reduceDIte]
    have hEq : (fun c => W ⟨i.val, hi⟩ c * (W u c + W v c)) =
        (fun c => W ⟨i.val, hi⟩ c * W u c + W ⟨i.val, hi⟩ c * W v c) := by
      funext c; exact Int.mul_add _ _ _
    rw [hEq, sumFin_add]
    exact Int.add_nonneg (hX ⟨i.val, hi⟩ u) (hX ⟨i.val, hi⟩ v)
  · have hi : i.val < n := of_decide_eq_true hbi
    have hj : j.val < n := of_decide_eq_true hbj
    simp only [hi, hj, ↓reduceDIte]
    exact hX ⟨i.val, hi⟩ ⟨j.val, hj⟩

/-- All-order Negative-Edge Subdivision Non-SPN Theorem. -/
theorem rank1_negative_edge_subdivision_not_SPN
    (n r : Nat) (A : Fin n → Fin n → Int) (W : Fin n → Fin r → Int)
    (u v : Fin n) (huv : u ≠ v) (c : Int)
    (hX : IsEntrywiseNonneg n (gramMatrix n r W))
    (hNeg : frobInner n A (gramMatrix n r W) < 0) :
    ¬ IsRationalSPN (n + 1) (subdivMat n A u v c) := by
  apply not_rationalSPN_of_gram_dual _ (subdivGram n r W u v)
  · exact subdivGram_nonneg n r W u v hX
  · rw [rank1_negative_edge_subdivision_dual_eq n r A W u v huv c]
    exact hNeg

-- ============================================================================
-- 6. All-order Positive-Edge Subdivision Reduction Lemma (Lemma 5.1) over Int
-- ============================================================================

theorem quadForm_scale (n : Nat) (c : Int) (A : Fin n → Fin n → Int) (x : Fin n → Int) :
    quadForm n (fun i j => c * A i j) x = c * quadForm n A x := by
  unfold quadForm
  have h1 : (fun i => sumFin n (fun j => c * A i j * x i * x j)) =
      (fun i => c * sumFin n (fun j => A i j * x i * x j)) := by
    funext i
    rw [← sumFin_mul_left]
    congr 1; funext j
    rw [Int.mul_assoc c (A i j) (x i), Int.mul_assoc c (A i j * x i) (x j)]
  rw [h1, sumFin_mul_left]

def posSubdivVec (n : Nat) (u v : Fin n) (b mu : Int) (i : Fin (n + 1)) : Int :=
  if i.val = n then mu
  else if i.val = v.val then -mu
  else if i.val = u.val then b
  else 0

/-- Integer-scaled positive-edge subdivision matrix `mu * A_tilde^(mu)`. -/
def posSubdivMat (n : Nat) (A : Fin n → Fin n → Int) (u v : Fin n) (b mu : Int)
    (i j : Fin (n + 1)) : Int :=
  mu * padZeroMat n A i j + 1 * posSubdivVec n u v b mu i * posSubdivVec n u v b mu j

/-- `0/1` Gram lift setting `x_{n+1} = x_v`. -/
def posSubdivGram (n r : Nat) (W : Fin n → Fin r → Int) (v : Fin n)
    (i : Fin (n + 1)) (col : Fin r) : Int :=
  if h : i.val < n then W ⟨i.val, h⟩ col else W v col

/-- All-order Positive-Edge Subdivision Reduction Lemma (Part a): preserves copositivity. -/
theorem positive_edge_subdivision_copositive
    (n : Nat) (A : Fin n → Fin n → Int) (u v : Fin n) (b mu : Int)
    (hmu : 0 ≤ mu) (hCop : IsCopositive n A) :
    IsCopositive (n + 1) (posSubdivMat n A u v b mu) := by
  intro x hx
  unfold posSubdivMat
  rw [quadForm_add, quadForm_scale, quadForm_padZero,
      quadForm_rank1 (n + 1) 1 (posSubdivVec n u v b mu) x, Int.one_mul]
  have h1 : 0 ≤ mu * quadForm n A (fun i => x i.castSucc) :=
    Int.mul_nonneg hmu (hCop _ (fun i => hx i.castSucc))
  have h2 : 0 ≤ sumFin (n + 1) (fun i => posSubdivVec n u v b mu i * x i) *
      sumFin (n + 1) (fun i => posSubdivVec n u v b mu i * x i) :=
    sq_nonneg_int _
  exact Int.add_nonneg h1 h2

theorem sumFin_posSubdivVec_eval (n : Nat) (u v : Fin n) (huv : u ≠ v)
    (b mu : Int) (y : Fin n → Int) :
    sumFin (n + 1) (fun i =>
      posSubdivVec n u v b mu i * (if h : i.val < n then y ⟨i.val, h⟩ else y v)) = b * y u := by
  change sumFin n (fun i =>
      posSubdivVec n u v b mu i.castSucc *
        (if h : i.castSucc.val < n then y ⟨i.castSucc.val, h⟩ else y v)) +
    posSubdivVec n u v b mu ⟨n, Nat.lt_succ_self n⟩ *
      (if h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n then y ⟨n, h⟩ else y v) = b * y u
  have hLast : posSubdivVec n u v b mu ⟨n, Nat.lt_succ_self n⟩ *
      (if h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n then y ⟨n, h⟩ else y v) =
      mu * y v := by
    simp [posSubdivVec]
  rw [hLast]
  have hvu : v ≠ u := fun h => huv h.symm
  have hSplit : sumFin n (fun i =>
      posSubdivVec n u v b mu i.castSucc *
        (if h : i.castSucc.val < n then y ⟨i.castSucc.val, h⟩ else y v)) =
      sumFin n (fun i => (if i = v then -(mu * y i) else 0) + (if i = u then b * y i else 0)) := by
    congr 1; funext i
    have hi : i.castSucc.val < n := i.isLt
    have hne : i.castSucc.val ≠ n := Nat.ne_of_lt hi
    simp only [posSubdivVec, hi, hne, ↓reduceIte]
    cases hv : decide (i = v) with
    | true =>
      have hiv : i = v := of_decide_eq_true hv
      subst hiv
      simp [hvu, Int.neg_mul]
    | false =>
      have hiv : i ≠ v := of_decide_eq_false hv
      have h1 : i.val ≠ v.val := fun h => hiv (Fin.ext h)
      cases hu : decide (i = u) with
      | true =>
        have hiu : i = u := of_decide_eq_true hu
        subst hiu
        simp [h1, hiv]
      | false =>
        have hiu : i ≠ u := of_decide_eq_false hu
        have h2 : i.val ≠ u.val := fun h => hiu (Fin.ext h)
        simp [hiv, hiu, h1, h2]
  rw [hSplit, sumFin_add, sumFin_delta n (fun i => -(mu * y i)) v,
      sumFin_delta n (fun i => b * y i) u]
  omega

/-- All-order Positive-Edge Subdivision Reduction Lemma (Part b): exact dual pairing identity. -/
theorem positive_edge_subdivision_dual_eq
    (n r : Nat) (A : Fin n → Fin n → Int) (W : Fin n → Fin r → Int)
    (u v : Fin n) (huv : u ≠ v) (b mu : Int) :
    frobInner (n + 1) (posSubdivMat n A u v b mu)
      (gramMatrix (n + 1) r (posSubdivGram n r W v)) =
    mu * frobInner n A (gramMatrix n r W) + (b * b) * gramMatrix n r W u u := by
  rw [frobInner_gram_eq_sum_quad, frobInner_gram_eq_sum_quad]
  have hBody : (fun col : Fin r =>
      quadForm (n + 1) (posSubdivMat n A u v b mu) (fun i => posSubdivGram n r W v i col)) =
      (fun col : Fin r =>
        mu * quadForm n A (fun i => W i col) + (b * b) * (W u col * W u col)) := by
    funext col
    unfold posSubdivMat
    rw [quadForm_add, quadForm_scale, quadForm_padZero,
        quadForm_rank1 (n + 1) 1 (posSubdivVec n u v b mu) (fun i => posSubdivGram n r W v i col),
        Int.one_mul]
    have hEval := sumFin_posSubdivVec_eval n u v huv b mu (fun i => W i col)
    have hSub : (fun i : Fin (n + 1) =>
        posSubdivVec n u v b mu i * posSubdivGram n r W v i col) =
        (fun i : Fin (n + 1) =>
          posSubdivVec n u v b mu i * (if h : i.val < n then W ⟨i.val, h⟩ col else W v col)) := by
      funext i; rfl
    rw [hSub, hEval]
    have hCast : (fun i : Fin n => posSubdivGram n r W v i.castSucc col) = (fun i => W i col) := by
      funext i; simp [posSubdivGram, i.isLt]
    rw [hCast]
    have hSq : (b * W u col) * (b * W u col) = (b * b) * (W u col * W u col) := by
      rw [Int.mul_assoc, Int.mul_left_comm (W u col) b (W u col), ← Int.mul_assoc]
    rw [hSq]
  rw [hBody, sumFin_add, sumFin_mul_left, sumFin_mul_left]
  rfl

theorem posSubdivGram_nonneg (n r : Nat) (W : Fin n → Fin r → Int) (v : Fin n)
    (hX : IsEntrywiseNonneg n (gramMatrix n r W)) :
    IsEntrywiseNonneg (n + 1) (gramMatrix (n + 1) r (posSubdivGram n r W v)) := by
  intro i j
  unfold gramMatrix posSubdivGram
  cases hbi : decide (i.val < n) <;> cases hbj : decide (j.val < n)
  · have hi : ¬ i.val < n := of_decide_eq_false hbi
    have hj : ¬ j.val < n := of_decide_eq_false hbj
    simp only [hi, hj, ↓reduceDIte]
    exact hX v v
  · have hi : ¬ i.val < n := of_decide_eq_false hbi
    have hj : j.val < n := of_decide_eq_true hbj
    simp only [hi, hj, ↓reduceDIte]
    exact hX v ⟨j.val, hj⟩
  · have hi : i.val < n := of_decide_eq_true hbi
    have hj : ¬ j.val < n := of_decide_eq_false hbj
    simp only [hi, hj, ↓reduceDIte]
    exact hX ⟨i.val, hi⟩ v
  · have hi : i.val < n := of_decide_eq_true hbi
    have hj : j.val < n := of_decide_eq_true hbj
    simp only [hi, hj, ↓reduceDIte]
    exact hX ⟨i.val, hi⟩ ⟨j.val, hj⟩

/-- All-order Positive-Edge Subdivision Reduction Lemma (Part c): preserves non-SPN-ness. -/
theorem positive_edge_subdivision_not_SPN
    (n r : Nat) (A : Fin n → Fin n → Int) (W : Fin n → Fin r → Int)
    (u v : Fin n) (huv : u ≠ v) (b mu : Int)
    (hX : IsEntrywiseNonneg n (gramMatrix n r W))
    (hNeg : mu * frobInner n A (gramMatrix n r W) + (b * b) * gramMatrix n r W u u < 0) :
    ¬ IsRationalSPN (n + 1) (posSubdivMat n A u v b mu) := by
  apply not_rationalSPN_of_gram_dual _ (posSubdivGram n r W v)
  · exact posSubdivGram_nonneg n r W v hX
  · rw [positive_edge_subdivision_dual_eq n r A W u v huv b mu]
    exact hNeg

-- ============================================================================
-- 7. Explicit 10x10 integer matrix A10 on H_4 = Theta(1,3,3,3,3)_{(-,M,M,M,M)}
-- ============================================================================

def padZero6to10 (A : Fin 6 → Fin 6 → Int) (i j : Fin 10) : Int :=
  if h : i.val < 6 ∧ j.val < 6 then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

theorem quadForm_padZero6to10 (A : Fin 6 → Fin 6 → Int) (x : Fin 10 → Int) :
    quadForm 10 (padZero6to10 A) x =
      quadForm 6 A (fun i => x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩) := by
  unfold quadForm
  have h10 : ∀ (f : Fin 10 → Int),
      sumFin 10 f = sumFin 6 (fun i => f ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩) +
        f 6 + f 7 + f 8 + f 9 := fun _ => rfl
  rw [h10]
  have hRowZero : ∀ (k : Fin 10), 6 ≤ k.val →
      sumFin 10 (fun j => padZero6to10 A k j * x k * x j) = 0 := by
    intro k hk
    apply sumFin_zero_fn
    intro j
    have hnot : ¬ (k.val < 6 ∧ j.val < 6) := by omega
    simp [padZero6to10, hnot]
  rw [hRowZero 6 (by decide), hRowZero 7 (by decide),
      hRowZero 8 (by decide), hRowZero 9 (by decide)]
  have hMain : sumFin 6 (fun i =>
      sumFin 10 (fun j =>
        padZero6to10 A ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ j *
          x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ * x j)) =
      sumFin 6 (fun i => sumFin 6 (fun j =>
        A i j * x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ *
          x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)) := by
    congr 1; funext i
    rw [h10]
    have hColZero : ∀ (k : Fin 10), 6 ≤ k.val →
        padZero6to10 A ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ k *
          x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ * x k = 0 := by
      intro k hk
      have hnk : ¬ k.val < 6 := by omega
      simp [padZero6to10, hnk]
    rw [hColZero 6 (by decide), hColZero 7 (by decide),
        hColZero 8 (by decide), hColZero 9 (by decide)]
    have hInner : sumFin 6 (fun j =>
        padZero6to10 A ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
          ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ *
          x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ *
          x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) =
        sumFin 6 (fun j =>
          A i j * x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ *
            x ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) := by
      congr 1; funext j
      simp [padZero6to10, i.isLt, j.isLt]
    rw [hInner]
    omega
  rw [hMain]
  dsimp only
  omega

def vH4_1 : Fin 10 → Int
  | ⟨1, _⟩ => -2000 | ⟨2, _⟩ => 3 | ⟨6, _⟩ => 2000 | _ => 0

def vH4_2 : Fin 10 → Int
  | ⟨1, _⟩ => -2000 | ⟨3, _⟩ => 4 | ⟨7, _⟩ => 2000 | _ => 0

def vH4_3 : Fin 10 → Int
  | ⟨0, _⟩ => -2000 | ⟨4, _⟩ => 4 | ⟨8, _⟩ => 2000 | _ => 0

def vH4_4 : Fin 10 → Int
  | ⟨0, _⟩ => -2000 | ⟨5, _⟩ => 3 | ⟨9, _⟩ => 2000 | _ => 0

def A10 (i j : Fin 10) : Int :=
  20 * padZero6to10 M_int i j +
    (1 * vH4_1 i * vH4_1 j + 1 * vH4_2 i * vH4_2 j) +
    (1 * vH4_3 i * vH4_3 j + 1 * vH4_4 i * vH4_4 j)

def W10 : Fin 10 → Fin 3 → Int
  | ⟨0, _⟩, c => W6 0 c
  | ⟨1, _⟩, c => W6 1 c
  | ⟨2, _⟩, c => W6 2 c
  | ⟨3, _⟩, c => W6 3 c
  | ⟨4, _⟩, c => W6 4 c
  | ⟨5, _⟩, c => W6 5 c
  | ⟨6, _⟩, c => W6 1 c
  | ⟨7, _⟩, c => W6 1 c
  | ⟨8, _⟩, c => W6 0 c
  | ⟨9, _⟩, c => W6 0 c

theorem A10_symm : ∀ i j : Fin 10, A10 i j = A10 j i := by decide

/-- Exact signed-graph check for `H_4 = Theta(1,3,3,3,3)_{(-,M,M,M,M)}`:
    13 edges (9 negative, 4 positive), all other off-diagonal entries zero. -/
theorem A10_signed_graph_H4 :
    (∀ i j : Fin 10, i.val < j.val →
      (A10 i j < 0 ↔
        ((i.val = 0 ∧ j.val = 1) ∨
         (i.val = 0 ∧ j.val = 2) ∨ (i.val = 0 ∧ j.val = 3) ∨
         (i.val = 0 ∧ j.val = 8) ∨ (i.val = 0 ∧ j.val = 9) ∨
         (i.val = 1 ∧ j.val = 4) ∨ (i.val = 1 ∧ j.val = 5) ∨
         (i.val = 1 ∧ j.val = 6) ∨ (i.val = 1 ∧ j.val = 7)))) ∧
    (∀ i j : Fin 10, i.val < j.val →
      (0 < A10 i j ↔
        ((i.val = 2 ∧ j.val = 6) ∨ (i.val = 3 ∧ j.val = 7) ∨
         (i.val = 4 ∧ j.val = 8) ∨ (i.val = 5 ∧ j.val = 9)))) := by
  constructor <;> decide

theorem A10_copositive : IsCopositive 10 A10 := by
  intro x hx
  unfold A10
  rw [quadForm_add, quadForm_add, quadForm_add, quadForm_add,
      quadForm_scale, quadForm_padZero6to10,
      quadForm_rank1 10 1 vH4_1 x, quadForm_rank1 10 1 vH4_2 x,
      quadForm_rank1 10 1 vH4_3 x, quadForm_rank1 10 1 vH4_4 x,
      Int.one_mul, Int.one_mul, Int.one_mul, Int.one_mul]
  have hM : 0 ≤ 20 * quadForm 6 M_int
      (fun i => x ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩) :=
    Int.mul_nonneg (by decide)
      (M_int_copositive _ (fun i => hx ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩))
  have h1 : 0 ≤ sumFin 10 (fun i => vH4_1 i * x i) * sumFin 10 (fun i => vH4_1 i * x i) :=
    sq_nonneg_int _
  have h2 : 0 ≤ sumFin 10 (fun i => vH4_2 i * x i) * sumFin 10 (fun i => vH4_2 i * x i) :=
    sq_nonneg_int _
  have h3 : 0 ≤ sumFin 10 (fun i => vH4_3 i * x i) * sumFin 10 (fun i => vH4_3 i * x i) :=
    sq_nonneg_int _
  have h4 : 0 ≤ sumFin 10 (fun i => vH4_4 i * x i) * sumFin 10 (fun i => vH4_4 i * x i) :=
    sq_nonneg_int _
  exact Int.add_nonneg (Int.add_nonneg hM (Int.add_nonneg h1 h2)) (Int.add_nonneg h3 h4)

theorem X10_nonneg : IsEntrywiseNonneg 10 (gramMatrix 10 3 W10) := by
  unfold IsEntrywiseNonneg
  decide

theorem A10_frob_X10 : frobInner 10 A10 (gramMatrix 10 3 W10) = -12500 := by decide

theorem A10_not_SPN : ¬ IsRationalSPN 10 A10 :=
  not_rationalSPN_of_gram_dual A10 W10 X10_nonneg (by rw [A10_frob_X10]; decide)

end SpnGraphs
