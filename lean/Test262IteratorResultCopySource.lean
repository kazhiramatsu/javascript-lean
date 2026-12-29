import Test262IteratorRowsSetup
import ObjectIdentityCompare

/-! A completed source can omit value. Another source returns one
persistent object. The helper's returned object has a fresh identity.
An absent property is checked along the prototype chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorResultCopy
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response allocate root stuck data)
open IteratorGuest (arrays)
open IteratorInputs (userNext)
open Assignment.Closing (Hooks)

def terminal : Object :=
  {prototype := some root,properties := [(IteratorResult.doneKey,.fresh (IteratorClosure.on true))]}

def answer (h : Memory) : Option ObjectId → Response
  | none => allocate h terminal
  | some j => (.normal (.object j),h)

def calls (i : ObjectId) (output : Option ObjectId) : Calls Cell := fun fn self args h =>
  if fn = userNext then
    if self = .object i ∧ args = [] then answer h output else stuck h
  else arrays.call fn self args h

def ops (i : ObjectId) (output : Option ObjectId) : Hooks Cell :=
  ⟨calls i output,fun h fn => fn == userNext || arrays.callable h fn⟩

theorem terminal_call (h : Memory) (i : ObjectId) :
    calls i none userNext (.object i) [] h = allocate h terminal := by
  rw [calls,ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]
  rfl

theorem persistent (h : Memory) (i j : ObjectId) :
    calls i (some j) userNext (.object i) [] h = (.normal (.object j),h) := by
  rw [calls,ite_eq_left rfl,ite_eq_left ⟨rfl,rfl⟩]
  rfl

theorem terminal_value : terminal.own IteratorResult.valueKey = none := rfl

def absent (h : Memory) (i : ObjectId) :=
  match search h i extra h.nodes.length with
  | some none => true
  | _ => false

theorem absent_read {h i} (ok : absent h i = true) (call : Calls Cell) :
    Get call h i extra (.object i) h.nodes.length (.normal .undef,h) := by
  unfold absent at ok
  split at ok
  next got => exact ⟨none,search_iff.mpr got,.absent⟩
  · cases ok

def compare (h : Memory) (original fresh : ObjectId) (t : Memory) (x : Literal)
    (same : Bool) (tag : Datum) : Bool :=
  decide (h.node original = some x.object ∧ t.node original = some x.object ∧ h.node fresh = none) &&
  decide (Identity.same (.object original) (.object fresh) = same) &&
  absent t fresh && decide (tag = .undef)

def Compared (h : Memory) (original fresh : ObjectId) (t : Memory) (x : Literal)
    (same : Bool) (tag : Datum) :=
  h.node original = some x.object ∧ t.node original = some x.object ∧ h.node fresh = none ∧ original ≠ fresh ∧
  same = false ∧ tag = .undef ∧
  ∀ call : Calls Cell, Get call t fresh extra (.object fresh) t.nodes.length (.normal .undef,t)

theorem compared {h original fresh t x same tag}
    (ok : compare h original fresh t x same tag = true) :
    Compared h original fresh t x same tag := by
  obtain ⟨more,d⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨more,c⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨used,retained,unused⟩ := of_decide_eq_true a
  have ne : original ≠ fresh := by
    intro eq
    rw [eq,unused] at used
    cases used
  refine ⟨used,retained,unused,ne,?_,of_decide_eq_true d,absent_read c⟩
  cases same with
  | false => rfl
  | true => exact False.elim (ne ((Identity.references _ _).mp (of_decide_eq_true b)))

end JsProof.Test262.IteratorResultCopy
