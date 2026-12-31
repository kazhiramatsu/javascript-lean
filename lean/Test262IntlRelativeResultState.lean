import Test262IntlRelativeResultProbes
import Test262IntlRelativeResultInput
import ObjectIsArray

/-!
Scoped result heap. Reserve ids 0 and 1 for Object.prototype and
Array.prototype. Only the result array and its fresh cells are visible
to the harness. The phantom class slots never modify their identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeResult
open Values Objects


open Classes (Store)
open IntlPluralProperties (Checked)
open Intl.Relative (Part build refs)
open Intl.ListParts (Seen)
open ArrayCallback.Dense (buffer)
open Assign (lengthKey indexKey)
open IntlRelativeMatch (empty)

def materialize (a b c : Part) : Store :=
  ⟨(build empty [a,b,c]).nodes,{}⟩

def contents : List Objects.Value := [.object 3,.object 4,.object 5]
def array := buffer (some 1) contents
def brands : Arrays.Brands Classes.Memory :=
  ⟨fun _ i => decide (i = 1 ∨ i = 2),fun _ _ => .ordinary⟩

structure ArrayFacts (h : Store) : Prop where
  live : h.node 2 = some array
  classified : Arrays.Classifies brands h (.object 2) (.normal true)
  parent : array.prototype = some 1
  length : Seen h 2 lengthKey (ArrayCallback.indexValue 3)
  first : Seen h 2 (indexKey 0) (.object 3)
  middle : Seen h 2 (indexKey 1) (.object 4)
  last : Seen h 2 (indexKey 2) (.object 5)

theorem arrayFacts {h : Store} (here : h.node 2 = some array) : ArrayFacts h :=
  ⟨here,.array here rfl,rfl,fun _ => ⟨_,.own here rfl,.data⟩,
    fun _ => ⟨_,.own here rfl,.data⟩,fun _ => ⟨_,.own here rfl,.data⟩,
    fun _ => ⟨_,.own here rfl,.data⟩⟩

/-- Every use of parts[index] during verifyProperty can resolve against
the same array, even across successful descriptor deletions. -/
theorem stable {h t : Store} {rs i} (a : ArrayFacts h) (different : 2 ≠ i)
    (step : Checked i h rs t) : ArrayFacts t :=
  arrayFacts ((step.preserved different).trans a.live)

inductive Consults (i : ObjectId) : Store → IntlPluralProperties.Requests → Store → Prop where
  | done : ArrayFacts h → Consults i h [] h
  | step : ArrayFacts h → Seen h 2 (indexKey (i-3)) (.object i) → Checked i h [r] t →
      Consults i t rs u → Consults i h (r::rs) u

theorem consults {h t : Store} {i rs} (done : Checked i h rs t)
    (a : ArrayFacts h) (range : i = 3 ∨ i = 4 ∨ i = 5) : Consults i h rs t := by
  have ne : 2 ≠ i := by rcases range with rfl|rfl|rfl <;> decide
  have fetch {s : Store} (live : ArrayFacts s) : Seen s 2 (indexKey (i-3)) (.object i) := by
    rcases range with rfl|rfl|rfl
    · exact live.first
    · exact live.middle
    · exact live.last
  induction done with
  | done => exact .done a
  | absent here miss _ ih => exact .step a (fetch a) (.absent here miss .done) (ih a)
  | present tested frame live miss _ ih =>
    exact .step a (fetch a) (.present tested frame live miss .done)
      (ih (arrayFacts ((frame 2 ne).trans a.live)))

structure Inspected (i : ObjectId) (p : Part) (h t : Store) : Prop where
  arrayBefore : ArrayFacts h
  found : h.node i = some p.view
  proto : p.view.prototype = some 0
  checked : Checked i h (requests p) t
  arrayAfter : ArrayFacts t
  repeated : Consults i h (requests p) t

theorem inspect {h : Store} {p i} (node : h.node i = some (Intl.Relative.Part.view p))
    (a : ArrayFacts h) (range : i = 3 ∨ i = 4 ∨ i = 5) : ∃ t, Inspected i p h t := by
  obtain ⟨t,ok⟩ := probed node
  have ne : 2 ≠ i := by rcases range with rfl|rfl|rfl <;> decide
  refine ⟨t,a,node,?_,ok,stable a ne ok,consults ok a range⟩
  obtain ⟨_,_,u⟩ := p
  cases u <;> rfl

theorem walked (a b c : Part) :
    ∃ h t u, Inspected 3 a (materialize a b c) h ∧ Inspected 4 b h t ∧ Inspected 5 c t u := by
  have base : ArrayFacts (materialize a b c) := arrayFacts rfl
  obtain ⟨h,l⟩ := inspect (p:=a) (i:=3) rfl base (by decide)
  obtain ⟨t,m⟩ := inspect (p:=b) (l.checked.preserved (j:=4) (by decide))
    l.arrayAfter (by decide)
  obtain ⟨u,r⟩ := inspect (p:=c) ((m.checked.preserved (j:=5) (by decide)).trans
    (l.checked.preserved (j:=5) (by decide))) m.arrayAfter (by decide)
  exact ⟨h,t,u,l,m,r⟩

end JsProof.Test262.IntlRelativeResult
