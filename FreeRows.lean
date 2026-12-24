import Std

/- Exact integer part of the Jeandel cover. Coordinates run through all
   integers. No symbolic configuration is assumed to arise by rounding. -/

namespace FreeRows

inductive Shear where
  | one | up | um | vp | vm

def act : Shear → Int → Int → Int × Int
  | .one, x, y => (8*x, 8*y)
  | .up,  x, y => (8*x+24*y, 8*y)
  | .um,  x, y => (8*x-24*y, 8*y)
  | .vp,  x, y => (8*x, 8*y+24*x)
  | .vm,  x, y => (8*x, 8*y-24*x)

def norm (x y : Int) := max (max x (-x)) (max y (-y))

theorem expands (s : Shear) (x y : Int) :
    2 * norm x y ≤ norm (act s x y).1 (act s x y).2 := by
  cases s <;> simp only [act, norm] <;> omega

theorem bounded (v : Int → Int) (B : Int) (hb : ∀ j, v j ≤ B)
    (hg : ∀ j, 2 * v j - 132 ≤ v (j + 1)) (j : Int) : v j ≤ 132 := by
  apply Classical.byContradiction
  intro h
  have hh : ∀ n : Nat, 133 + (n:Int) ≤ v (j + (n:Int)) := by
    intro n
    induction n with
    | zero => simpa using (show 133 ≤ v j by omega)
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc j]
      have he := hg (j + (n:Int))
      omega
  have hpos := hh B.toNat
  have hu := hb (j + (B.toNat : Int))
  omega

def total (u : Int → Int) (l : Int) : Nat → Int
  | 0 => 0
  | n+1 => total u l n + u (l + (n:Int))

theorem totalBounds (u : Int → Int) (h : ∀ i, 0 ≤ u i ∧ u i ≤ 131072)
    (l : Int) (n : Nat) :
    0 ≤ total u l n ∧ total u l n ≤ 131072 * (n:Int) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Int.natCast_succ]
    have hi := h (l + (n:Int))
    omega

theorem transport (x y x' y' ex ey : Int → Int) (s : Shear) (bx by' : Int)
    (hx : ∀ i, x' i = (act s (x i) (y i)).1 - 131072*bx + ex (i+1) - ex i)
    (hy : ∀ i, y' i = (act s (x i) (y i)).2 - 131072*by' + ey (i+1) - ey i)
    (l : Int) (n : Nat) :
    total x' l n = (act s (total x l n) (total y l n)).1 -
       131072*((n:Int)*bx) + ex (l+(n:Int)) - ex l ∧
    total y' l n = (act s (total x l n) (total y l n)).2 -
       131072*((n:Int)*by') + ey (l+(n:Int)) - ey l := by
  induction n with
  | zero => cases s <;> simp [total, act]
  | succ n ih =>
    simp only [total, Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc l]
    have ix := hx (l + (n:Int))
    have iy := hy (l + (n:Int))
    cases s <;> simp only [act] at * <;> omega

theorem totalMod (u p : Int → Int) (l : Int) (n : Nat)
    (h : ∀ i, ∃ t : Int, p (i+1) - p i = u i + 131072*t) :
    ∃ t : Int, p (l+(n:Int)) - p l = total u l n + 131072*t := by
  induction n with
  | zero => exact ⟨0, by simp [total]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨k, hk⟩ := h (l + (n:Int))
    refine ⟨t+k, ?_⟩
    rw [total, Int.natCast_succ, ← Int.add_assoc l]
    omega

abbrev Field := Int → Int → Int

/-- The residue values are represented by arbitrary integer lifts.
    The precise alphabet bounds on b, p, q are not needed for soundness. -/
structure Cover where
  x : Field
  y : Field
  ex : Field
  ey : Field
  bx : Int → Int
  by' : Int → Int
  s : Int → Shear
  out : Field
  p : Field
  t : Field
  q : Int → Int → Int
  xbd : ∀ j i, 0 ≤ x j i ∧ x j i ≤ 131072
  ybd : ∀ j i, 0 ≤ y j i ∧ y j i ≤ 131072
  exbd : ∀ j i, -33 ≤ ex j i ∧ ex j i ≤ 33
  eybd : ∀ j i, -33 ≤ ey j i ∧ ey j i ≤ 33
  hx : ∀ j i, x (j+1) i = (act (s j) (x j i) (y j i)).1 -
      131072*bx j + ex j (i+1) - ex j i
  hy : ∀ j i, y (j+1) i = (act (s j) (x j i) (y j i)).2 -
      131072*by' j + ey j (i+1) - ey j i
  hp : ∀ j i, ∃ k : Int, p j (i+1) - p j i = x j i + 131072*k
  bit : ∀ j i, out j i = 0 ∨ out j i = 1
  state : ∀ j i, 0 ≤ t j i ∧ t j i ≤ 3
  ht : ∀ j i, t j (i+1) = t j i + out j i
  record : ∀ j i, out j i = 1 → p j i = q j (t j i)
  check : ∀ j k : Int, let a := q j 0 - 2*q j 1 + q j 2 - 131072*k
                       a < -132 ∨ 132 < a

def diff (u : Field) (l : Int) (n : Nat) (j : Int) :=
  total (u j) (l+(n:Int)) n - total (u j) l n

theorem diffTransport (c : Cover) (l : Int) (n : Nat) (j : Int) :
    let m := l + (n:Int)
    let r := m + (n:Int)
    let u := act (c.s j) (diff c.x l n j) (diff c.y l n j)
    diff c.x l n (j+1) = u.1 + c.ex j r - 2*c.ex j m + c.ex j l ∧
    diff c.y l n (j+1) = u.2 + c.ey j r - 2*c.ey j m + c.ey j l := by
  have aux := transport (c.x j) (c.y j) (c.x (j+1)) (c.y (j+1))
      (c.ex j) (c.ey j) (c.s j) (c.bx j) (c.by' j) (c.hx j) (c.hy j)
  have h1 := aux l n
  have h2 := aux (l+(n:Int)) n
  generalize c.s j = s at h1 h2 ⊢
  cases s <;> simp only [diff, act] at h1 h2 ⊢ <;> omega

theorem diffBound (c : Cover) (l : Int) (n : Nat) (j : Int) :
    norm (diff c.x l n j) (diff c.y l n j) ≤ 132 := by
  refine bounded (fun r => norm (diff c.x l n r) (diff c.y l n r))
     (131072*(n:Int)) ?_ ?_ j
  · intro r
    have hx := totalBounds (c.x r) (c.xbd r) l n
    have hy := totalBounds (c.y r) (c.ybd r) l n
    have kx := totalBounds (c.x r) (c.xbd r) (l+(n:Int)) n
    have ky := totalBounds (c.y r) (c.ybd r) (l+(n:Int)) n
    simp only [norm, diff]
    omega
  · intro r
    have hs := expands (c.s r) (diff c.x l n r) (diff c.y l n r)
    apply Int.le_trans (Int.sub_le_sub_right hs 132)
    have hd := diffTransport c l n r
    have h1 := c.exbd r l
    have h2 := c.exbd r (l+(n:Int))
    have h3 := c.exbd r (l+(n:Int)+(n:Int))
    have k1 := c.eybd r l
    have k2 := c.eybd r (l+(n:Int))
    have k3 := c.eybd r (l+(n:Int)+(n:Int))
    simp only [norm]
    omega

theorem afterMark (c : Cover) (j l m : Int) (hl : c.out j l = 1)
    (h : l < m) : c.t j l + 1 ≤ c.t j m := by
  have hh : ∀ n : Nat, c.t j l + 1 ≤ c.t j (l+1+(n:Int)) := by
    intro n
    induction n with
    | zero => simp [c.ht, hl]
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc, c.ht]
      have hv := c.bit j (l+1+(n:Int))
      omega
  have he := hh (m-l-1).toNat
  rwa [show l+1+((m-l-1).toNat : Int) = m by omega] at he

theorem noFour (c : Cover) (j i k l m : Int) (a : i < k) (b : k < l) (d : l < m)
    (hi : c.out j i = 1) (hk : c.out j k = 1) (hl : c.out j l = 1)
    (hm : c.out j m = 1) : False := by
  have low := c.state j i
  have high := c.state j (m+1)
  have u := afterMark c j i k hi a
  have v := afterMark c j k l hk b
  have w := afterMark c j l m hl d
  have z := c.ht j m
  omega

theorem noProgression (c : Cover) (j l : Int) (n : Nat) (hn : 0 < n)
    (hl : c.out j l = 1) (hm : c.out j (l+(n:Int)) = 1)
    (hr : c.out j (l+(n:Int)+(n:Int)) = 1) : False := by
  let m := l+(n:Int)
  let r := m+(n:Int)
  change c.out j m = 1 at hm
  change c.out j r = 1 at hr
  have low := c.state j l
  have high := c.state j (r+1)
  have u := afterMark c j l m hl (by unfold m; omega)
  have v := afterMark c j m r hm (by unfold r; omega)
  have w := c.ht j r
  have ql := c.record j l hl
  have qm := c.record j m hm
  have qr := c.record j r hr
  rw [show c.t j l = 0 by omega] at ql
  rw [show c.t j m = 1 by omega] at qm
  rw [show c.t j r = 2 by omega] at qr
  obtain ⟨a, ha⟩ := totalMod (c.x j) (c.p j) l n (c.hp j)
  obtain ⟨b, hb⟩ := totalMod (c.x j) (c.p j) m n (c.hp j)
  have h := diffBound c l n j
  have hd := c.check j (b-a)
  simp only [norm, diff] at h
  simp only [r, m] at qr qm hb
  omega

#print axioms expands
#print axioms bounded
#print axioms totalBounds
#print axioms transport
#print axioms totalMod
#print axioms diffTransport
#print axioms diffBound
#print axioms afterMark
#print axioms noFour
#print axioms noProgression

end FreeRows
