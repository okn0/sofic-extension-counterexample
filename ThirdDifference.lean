import FreeRows

/- Soundness for every finitely supported multiple of (t-1)^3, given
   its finite quotient. The actual quotient size is unrestricted.
   FreeRows.lean supplies only the matrix definition and expansion. -/
namespace ThirdDifference

open FreeRows

abbrev Stencil := List (Int × Int)

def pair (p : Stencil) (f : Int → Int) : Int :=
  match p with
  | [] => 0
  | (i,c) :: q => c * f i + pair q f

def weight : Stencil → Int
  | [] => 0
  | (_,c) :: q => max c (-c) + weight q

def d3 (f : Int → Int) (i : Int) :=
  f (i+3) - 3*f (i+2) + 3*f (i+1) - f i

def stencil3 : Stencil → Stencil
  | [] => []
  | (i,c) :: q => (i+3,c) :: (i+2,-3*c) :: (i+1,3*c) :: (i,-c) :: stencil3 q

theorem summation (p : Stencil) (f : Int → Int) :
    pair (stencil3 p) f = pair p (d3 f) := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    rcases a with ⟨i,c⟩
    simp only [stencil3, pair, ih, d3]
    grind

theorem add (p : Stencil) (f g : Int → Int) :
    pair p (fun i => f i + g i) = pair p f + pair p g := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    rcases a with ⟨i,c⟩
    simp only [pair, ih, Int.mul_add]
    omega

theorem scal (p : Stencil) (k : Int) (f : Int → Int) :
    pair p (fun i => k*f i) = k * pair p f := by
  induction p with
  | nil => simp [pair]
  | cons a q ih =>
    rcases a with ⟨i,c⟩
    simp only [pair, ih]
    grind

theorem boundedPair (p : Stencil) (f : Int → Int) (D : Int)
    (h : ∀ i, -D ≤ f i ∧ f i ≤ D) :
    -(D * weight p) ≤ pair p f ∧ pair p f ≤ D * weight p := by
  induction p with
  | nil => simp [pair, weight]
  | cons a q ih =>
    rcases a with ⟨i,c⟩
    have hi := h i
    simp only [pair, weight, Int.mul_add]
    by_cases hc : 0 ≤ c
    · rw [show max c (-c) = c by omega]
      have hlo := Int.mul_le_mul_of_nonneg_left hi.1 hc
      have hhi := Int.mul_le_mul_of_nonneg_left hi.2 hc
      rw [Int.mul_neg] at hlo
      rw [Int.mul_comm D c]
      omega
    · rw [show max c (-c) = -c by omega]
      have hn : 0 ≤ -c := by omega
      have hlo := Int.mul_le_mul_of_nonneg_left hi.1 hn
      have hhi := Int.mul_le_mul_of_nonneg_left hi.2 hn
      rw [Int.mul_neg, Int.neg_mul, Int.neg_mul] at hlo
      rw [Int.neg_mul, Int.neg_mul] at hhi
      rw [Int.mul_neg, Int.mul_comm D c]
      omega

theorem linearity (p : Stencil) (s : Shear) (f g : Int → Int) :
    (pair p (fun i => (act s (f i) (g i)).1),
     pair p (fun i => (act s (f i) (g i)).2)) =
     act s (pair p f) (pair p g) := by
  induction p with
  | nil => cases s <;> simp [pair, act]
  | cons a q ih =>
    rcases a with ⟨i,c⟩
    cases s <;> simp only [pair, act, Prod.mk.injEq] at ih ⊢ <;> grind

/-- Equality of Laurent polynomials allows merging equal indices before
    bounding the weight. -/
def Divisible (g b : Stencil) := ∀ f, pair g f = pair (stencil3 b) f

structure Local (Q : Int) where
  x : Field
  y : Field
  ex : Field
  ey : Field
  p : Field
  carry : Field
  s : Int → Shear
  bdX : ∀ j i, -8 ≤ x j i ∧ x j i ≤ 8
  bdY : ∀ j i, -8 ≤ y j i ∧ y j i ≤ 8
  bdEx : ∀ j i, -33 ≤ ex j i ∧ ex j i ≤ 33
  bdEy : ∀ j i, -33 ≤ ey j i ∧ ey j i ≤ 33
  tx : ∀ j i, x (j+1) i = (act (s j) (x j i) (y j i)).1 + d3 (ex j) i
  ty : ∀ j i, y (j+1) i = (act (s j) (x j i) (y j i)).2 + d3 (ey j) i
  hp : ∀ j i, d3 (p j) i = x j i + Q * carry j i

theorem transport3 {Q : Int} (a : Local Q) (g b : Stencil) (h : Divisible g b)
    (j : Int) :
    let u := act (a.s j) (pair b (a.x j)) (pair b (a.y j))
    pair b (a.x (j+1)) = u.1 + pair g (a.ex j) ∧
    pair b (a.y (j+1)) = u.2 + pair g (a.ey j) := by
  have h1 := linearity b (a.s j) (a.x j) (a.y j)
  have ix := congrArg Prod.fst h1
  have iy := congrArg Prod.snd h1
  dsimp only at ix iy ⊢
  rw [funext (a.tx j), funext (a.ty j), add, add, h _, h _, summation, summation, ix, iy]
  exact ⟨rfl, rfl⟩

theorem ceiling (v : Int → Int) (B D : Int) (hb : ∀ j, v j ≤ B)
    (hg : ∀ j, 2 * v j - D ≤ v (j + 1)) (j : Int) : v j ≤ D := by
  apply Classical.byContradiction
  intro h
  have hh : ∀ n : Nat, D+1 + (n:Int) ≤ v (j + (n:Int)) := by
    intro n
    induction n with
    | zero => simpa using (show D+1 ≤ v j by omega)
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc j]
      have he := hg (j + (n:Int))
      omega
  have hpos := hh (B-D).toNat
  have hu := hb (j + ((B-D).toNat : Int))
  omega

theorem globalBound {Q : Int} (a : Local Q) (g b : Stencil) (h : Divisible g b)
    (j : Int) :
    norm (pair b (a.x j)) (pair b (a.y j)) ≤ 33 * weight g := by
  refine ceiling (fun r => norm (pair b (a.x r)) (pair b (a.y r))) (8*weight b)
     (33*weight g) ?_ ?_ j
  · intro r
    have hx := boundedPair b _ 8 (a.bdX r)
    have hy := boundedPair b _ 8 (a.bdY r)
    simp only [norm]
    omega
  · intro r
    have hs := expands (a.s r) (pair b (a.x r)) (pair b (a.y r))
    apply Int.le_trans (Int.sub_le_sub_right hs (33*weight g))
    have he := boundedPair g _ 33 (a.bdEx r)
    have hf := boundedPair g _ 33 (a.bdEy r)
    have ht := transport3 a g b h r
    simp only [norm]
    omega

theorem reject {Q : Int} (a : Local Q) (g b : Stencil) (h : Divisible g b)
    (j L : Int) (hw : weight g ≤ L)
    (test : ∀ z : Int, let r := pair g (a.p j) - Q*z
                      r < -(33*L) ∨ 33*L < r) : False := by
  have hm : pair g (a.p j) = pair b (a.x j) + Q*pair b (a.carry j) := by
    rw [h _, summation, funext (a.hp j), add, scal]
  have hg := globalBound a g b h j
  have ht := test (pair b (a.carry j))
  simp only [norm] at hg
  omega

#print axioms summation
#print axioms add
#print axioms scal
#print axioms boundedPair
#print axioms linearity
#print axioms transport3
#print axioms ceiling
#print axioms globalBound
#print axioms reject

end ThirdDifference
