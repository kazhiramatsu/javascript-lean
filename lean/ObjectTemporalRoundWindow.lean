import ObjectTemporalRoundCivil

/-!
Rounding a month or year difference uses the two adjacent civil
dates on the origin's side of the calculation. A candidate need
not be trusted. Both actual endpoints must enclose the destination.
The directed distances include the sub-day coordinates.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

def orient (back : Bool) (n : Int) := if back then -n else n

def gap (back : Bool) (a b : Civil) := orient back (b.epoch - a.epoch)

def toward (a b : Civil) := decide (b.epoch < a.epoch)

def edge (a : Civil) (width : Int) (back : Bool) (q : Int) :=
  a.shift width (orient back q)

def proposeIndex (a b : Civil) (width : Int) (back : Bool) : Int :=
  let q := orient back (b.index - a.index) / width
  if gap back (edge a width back q) b < 0 then q-1 else q

def enclosed (a b : Civil) (width : Int) (back : Bool) (q : Int) :=
  decide (width = 1 ∨ width = 12) && decide (0 ≤ q) &&
    suitable a width (orient back q) && suitable a width (orient back (q+1)) &&
    decide (0 ≤ gap back (edge a width back q) b) &&
    decide (0 < gap back b (edge a width back (q+1)))

structure Window (a b : Civil) (width : Int) (back : Bool) (q : Int) : Prop where
  widthOK : width = 1 ∨ width = 12
  starts : 0 ≤ q
  near : Shift a width (orient back q) (edge a width back q)
  far : Shift a width (orient back (q+1)) (edge a width back (q+1))
  lower : 0 ≤ gap back (edge a width back q) b
  upper : 0 < gap back b (edge a width back (q+1))

variable {a b : Civil} {width q n : Int} {back : Bool} {m : Mode}

theorem window_found (ok : enclosed a b width back q = true) : Window a b width back q := by
  simp only [enclosed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨metric,pos⟩,lo⟩,hi⟩,lower⟩,upper⟩ := ok
  exact ⟨metric,pos,suitable_shift lo,suitable_shift hi,lower,upper⟩

def chooseIndex (m : Mode) (a b : Civil) (width : Int) (back : Bool) (q : Int) :=
  (m.unsigned back).choose q (gap back (edge a width back q) b)
    (gap back b (edge a width back (q+1)))

def calendar (m : Mode) (a b : Civil) (width : Int) : Option Int :=
  let back := toward a b
  let q := proposeIndex a b width back
  if enclosed a b width back q then some (orient back (chooseIndex m a b width back q))
  else none

structure Relative (m : Mode) (a b : Civil) (width n : Int) : Prop where
  direction : ∃ back q, back = toward a b ∧ Window a b width back q ∧
    n = orient back (chooseIndex m a b width back q)

theorem relative (ok : calendar m a b width = some n) : Relative m a b width n := by
  unfold calendar at ok
  dsimp only at ok
  split at ok
  · next h => exact ⟨_,_,rfl,window_found h,(Option.some.inj ok).symm⟩
  · cases ok

theorem Relative.endpoint (h : Relative m a b width n) :
    ∃ c, Shift a width n c := by
  obtain ⟨_,q,rfl,w,rfl⟩ := h.direction
  unfold chooseIndex
  rcases choose_bounds (m.unsigned (toward a b)) q (gap (toward a b) (edge a width (toward a b) q) b)
      (gap (toward a b) b (edge a width (toward a b) (q+1))) with l | u
  · rw [l]; exact ⟨_,w.near⟩
  · rw [u]; exact ⟨_,w.far⟩

end JsProof.Objects.Temporal.Rounding
