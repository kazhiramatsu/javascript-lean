import FlowResizeBatchArgument

/-! Validate against the current capacity at each direct call.
A caught error cannot perform any updates. A returning method must
complete its chosen transfer at the captured length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedRABBatch (outcome)
open ResizeAccess (enter enter_iff)
open TypedResizeComposition (snapshot snapshot_iff)

def Returned (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (job : Job) (t : Buffer) (d : Block) :=
  Trace (enter r e b) () (.normal (r.record e b)) () ∧
  ∃ n m, (r.record e b).length = some n ∧ Planned r e b n job m ∧ Executed r s e le b n t d m

def Tried (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (job : Job) (caught : Bool) (t : Buffer) (d : Block) :=
  if caught then Trace (enter r e b) () .typeError () ∧ t = s ∧ d = b
  else Returned r s e le b job t d

theorem tried_iff :
    Tried r s e le b j caught t d ↔ TypedRABBatch.Result r s e le b j (outcome caught) t d := by
  cases caught with
  | true =>
    change (Trace (enter r e b) () .typeError () ∧ t = s ∧ d = b) ↔
      TypedRABBatch.Result r s e le b j .typeError t d
    constructor
    · rintro ⟨bad,rfl,rfl⟩
      exact .rejected (enter_iff.mp bad)
    · intro h
      cases h with | rejected bad => exact ⟨enter_iff.mpr bad,rfl,rfl⟩
  | false =>
    change Returned r s e le b j t d ↔ TypedRABBatch.Result r s e le b j (.normal (.object owner)) t d
    constructor
    · rintro ⟨ok,_,_,len,plan,run⟩
      exact .returned (enter_iff.mp ok) len (planned_iff.mp plan) (executed_iff.mp run)
    · intro h
      cases h with
      | returned ok len plan run =>
        exact ⟨enter_iff.mpr ok,_,_,len,planned_iff.mpr plan,executed_iff.mpr run⟩

structure Invoked (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (j : Job) (caught : Bool) (t : Buffer) (d : Block) : Prop where
  lookup : Selected e j
  evaluated : Argument e j
  result : Tried r s e le b j caught t d
  stored : Trace (snapshot e le t d) () () ()

theorem invoked_iff : Invoked r s e le b j caught t d ↔ TypedRABBatch.Invoked r s e le b j caught t d :=
  ⟨fun h => ⟨selected_iff.mp h.lookup,argument_iff.mp h.evaluated,tried_iff.mp h.result,
      snapshot_iff.mp h.stored⟩,
   fun h => ⟨selected_iff.mpr h.method,argument_iff.mpr h.argument,tried_iff.mpr h.ran,
      snapshot_iff.mpr h.stored⟩⟩

theorem unchanged (ok : Invoked r s e le b j true t d) : t = s ∧ d = b :=
  ok.result.2

end JsProof.Test262.ResizeBatch
