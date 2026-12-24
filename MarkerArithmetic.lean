import Std

/- Arithmetic supporting the fixed-source construction A1.  All positions,
   including the origin of each block, may be arbitrary integers. -/

namespace MarkerArithmetic

def tested (f : Int → Int) (b x y : Int) : Int :=
  -f b + 3*f (b+x) - 2*f (b+2*x) - f (b+2*x+y) + f (b+3*x+y)

theorem moment0 (b x y : Int) : tested (fun _ => 1) b x y = 0 := by
  rfl

theorem moment1 (b x y : Int) : tested (fun i => i) b x y = 0 := by
  simp only [tested]
  omega

theorem moment2 (b x y : Int) :
    tested (fun i => i*i) b x y = 2*x*y := by
  unfold tested
  grind

def h (i : Int) := i*(i-1)/2

theorem twiceH (i : Int) : 2*h i = i*(i-1) := by
  unfold h
  have he : ∃ j : Int, i = j+j ∨ i = j+j+1 := by
    exact ⟨i/2, by omega⟩
  obtain ⟨j, rfl|rfl⟩ := he
  · have hk : (j+j)*(j+j-1) = 2*(j*(j+j-1)) := by grind
    rw [hk]
    omega
  · have hk : (j+j+1)*(j+j+1-1) = 2*((j+j+1)*j) := by grind
    rw [hk]
    omega

theorem hTest (b x y : Int) : tested h b x y = x*y := by
  have he := twiceH b
  have h1 := twiceH (b+x)
  have h2 := twiceH (b+2*x)
  have h3 := twiceH (b+2*x+y)
  have h4 := twiceH (b+3*x+y)
  suffices 2 * tested h b x y = 2*(x*y) by omega
  unfold tested
  grind

theorem hStep (i : Int) : h (i+1) - h i = i := by
  have he := twiceH i
  have hf := twiceH (i+1)
  have hg : (i+1)*(i+1-1) = i*(i-1)+2*i := by grind
  omega

theorem hThird (i : Int) :
    h (i+3) - 3*h (i+2) + 3*h (i+1) - h i = 0 := by
  have h0 := hStep i
  have h1 := hStep (i+1)
  have h2 := hStep (i+2)
  rw [show i+1+1 = i+2 by omega] at h1
  rw [show i+2+1 = i+3 by omega] at h2
  omega

def jump (i j : Int) := (h (j+1) - h j) - (h (i+1) - h i)

theorem jumpEq (i j : Int) : jump i j = j-i := by
  unfold jump
  rw [hStep, hStep]

theorem gate (b x y z i j k l : Int) :
    tested h b (x+2) (y+2)
       - (jump i (i+(z+2)) + 2*jump j (j+(x+2)) +
          2*jump k (k+(y+2)) - 6*jump l (l+1)) = x*y-z := by
  rw [hTest, jumpEq, jumpEq, jumpEq, jumpEq]
  grind

theorem noInject (N : Nat) : ∀ f : Nat → Fin N, Function.Injective f → False := by
  induction N with
  | zero =>
    intro f _
    have h := (f 0).isLt
    omega
  | succ n ih =>
    intro f inj
    have sep (i : Nat) : (f (i+1)).val ≠ (f 0).val := by
      intro h
      have he := inj (Fin.ext h)
      omega
    let g : Nat → Fin n := fun i => ⟨if (f (i+1)).val < (f 0).val then
        (f (i+1)).val else (f (i+1)).val-1, by
          have he := sep i
          have hf := (f (i+1)).isLt
          have hf0 := (f 0).isLt
          split <;> omega⟩
    apply ih g
    intro i j he
    have hv := congrArg Fin.val he
    simp only [g] at hv
    have hi := sep i
    have hj := sep j
    have hval : (f (i+1)).val = (f (j+1)).val := by split at hv <;> split at hv <;> omega
    have h0 := inj (Fin.ext hval)
    omega

/-- A family with diagonal failure off the acceptance language cannot
    be recognized by any fixed finite set of states. -/
theorem infiniteStates (N : Nat) (state : Nat → Fin N) (ok : Fin N → Nat → Prop)
    (h : ∀ a b, ok (state a) b ↔ a ≠ b) : False := by
  have inj : Function.Injective state := by
    intro a b he
    apply Classical.byContradiction
    intro hn
    have hy := (h a b).mpr hn
    rw [he] at hy
    exact (h b b).mp hy rfl
  exact noInject N state inj

#print axioms noInject
#print axioms moment0
#print axioms moment1
#print axioms moment2
#print axioms twiceH
#print axioms hTest
#print axioms hStep
#print axioms hThird
#print axioms jumpEq
#print axioms gate
#print axioms infiniteStates

end MarkerArithmetic
