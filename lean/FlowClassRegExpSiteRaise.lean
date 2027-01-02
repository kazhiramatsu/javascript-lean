import FlowClassRegExpSiteFlagValue
import Test262RegExpMatchError

/-! A throwing accessor and a throwing constructor are different
    operations. The accessor is registered during setup. The constructor
    allocates its exception on invocation after its receiver was allocated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue)
open Flow.Linear.Commands (receipt)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpCursor.CursorFlow (literalFields record_effect)
open PrimitiveHome (key)
open StringScripts (World proto)
open StringScripts.StringFlow (allocate)
open StringFlags (Realm)
open SpeciesConstructor (ctorKey)

def badGetter (k : Key) : Plan ObjectId :=
  (heapCell.embed (allocate (proto 0))).bind fun i =>
  (heapCell.embed (allocate (proto RegExpIterator.functionPrototype))).bind fun fn =>
    .read fun r =>
    let u := r.heap.setNode i (proto 0 [(k,.accessor (some fn) none true true)])
    .write ⟨u,{r.scope with callbacks := (fn,.error) :: r.scope.callbacks}⟩ (.done i)

theorem raised (k r) : effect (badGetter k) r = some (raising r k) := rfl

def fail : Handler Unit := fun _ _ _ =>
  (allocate (proto 6)).bind fun e => .done (.throwValue (.object e))

theorem fails : Handles fail RegExpMatchError.build := by
  intro b self args h out t
  rw [Flow.Linear.runs_iff]
  rfl

theorem failure_exact (h self args) :
    ∃ e t, Runs machine (fail () self args) h (.throwValue (.object e)) t ∧
      h.node e = none ∧ t.node e = some (proto 6) :=
  ⟨_,_,Flow.Linear.runs_iff.mpr rfl,h.allocate_fresh _,h.node_allocate _⟩

end JsProof.Test262.RegExpMatch.SpeciesFlow
