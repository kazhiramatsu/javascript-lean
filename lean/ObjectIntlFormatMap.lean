import ObjectIntlFormatSeries
import ObjectArrayDenseMap

/-!
Relate the value projections of the two callbacks to two ordered
dense map executions. Their arrays have different identities, but
all own element descriptors agree and both source arrays are preserved.
The unobservable private formatter allocations are tracked separately
by CallsInOrder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
open Locales (text)
open ArrayCallback.DenseMap (Mapped Filled execute)
open ArrayCallback.Dense (buffer)

def reference (d : Data) (r : Request) (v : Value) : Value :=
  ((callback d (startAt d r) (fn d r) .undef [v]).map text).getD .undef

def wrapped (d : Data) (r : Request) (v : Value) : Value :=
  match unpack v with
  | some x => text (answer d r x)
  | none => .undef

def values (xs : List Input) := xs.map Input.value
def outputs (d : Data) (r : Request) (xs : List Input) := (xs.map (answer d r)).map text

theorem maps (d : Data) (r : Request) (xs : List Input) :
    (values xs).map (reference d r) = outputs d r xs ∧
    (values xs).map (wrapped d r) = outputs d r xs := by
  have c := (matched d r xs).constructed.active
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have direct : wrapped d r x.value = text (answer d r x) := by rw [wrapped,unpacked]
    have bound : reference d r x.value = text (answer d r x) := by
      have atHead : callback d (startAt d r) (fn d r) .undef [x.value] =
          some (answer d r x) := c.call _ x []
      rw [reference,atHead];rfl
    constructor
    · change reference d r x.value :: (values xs).map (reference d r) =
        text (answer d r x) :: outputs d r xs
      rw [bound,ih.1]
    · change wrapped d r x.value :: (values xs).map (wrapped d r) =
        text (answer d r x) :: outputs d r xs
      rw [direct,ih.2]

structure Copied {S : Type} (d : Data) (r : Request) (xs : List Input)
    (call : Calls S) (i a b : Nat) (h t u : Heap S) (p : Option ObjectId) : Prop where
  methods : Matched d r xs
  left : Mapped call h t i a (reference d r) p (values xs)
  right : Mapped call t u i b (wrapped d r) p (values xs)
  separate : h.nodes.length ≠ t.nodes.length
  first : Filled u h.nodes.length 0 (outputs d r xs)
  second : Filled u t.nodes.length 0 (outputs d r xs)

theorem copied {S : Type} (d : Data) (r : Request) (xs : List Input)
    (call : Calls S) (i a b : Nat) (h : Heap S) (p : Option ObjectId)
    (source : h.node i = some (buffer p (values xs))) (small : xs.length ≤ Arrays.maxLength) :
    ∃ t u, Copied d r xs call i a b h t u p := by
  have len : (values xs).length ≤ Arrays.maxLength := by
    rw [values,List.length_map];exact small
  obtain ⟨t,x⟩ := execute call a (reference d r) source len
  obtain ⟨u,y⟩ := execute call b (wrapped d r) (x.original.2 _ _ source) len
  have first := x.output
  have second := y.output
  rw [(maps d r xs).1] at first
  rw [(maps d r xs).2] at second
  obtain ⟨o,hit,_⟩ := x.shape
  refine ⟨t,u,matched _ _ _,x,y,?_,?_,second⟩
  · intro eq
    rw [eq,y.fresh] at hit
    cases hit
  · intro j v atIndex
    have out := first j v atIndex
    unfold ArrayCallback.DenseMap.field at out ⊢
    rw [y.original.2 _ _ hit]
    rw [hit] at out;exact out

end JsProof.Objects.Intl.Format
