import Test262TypedRABBatchCalls

/-!
Validation failures only satisfy the script inside the appropriate
TypeError assertion. Such a failure leaves the shared byte store
unchanged. Each successful direct method returns its own receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open TypedArrays.Ranges (Request Plan prepare Runs)
open TypedArrayFamily (projection address inherited)
open TypedArrayBrands (Entry resolve)
open TypedRange (operations ordinary start)

def outcome (caught : Bool) : Objects.Completion V :=
  if caught then .typeError else .normal (.object owner)

def invoke (big : Bool) (r : Region) (s : Buffer) (job : Job) (caught : Bool) :
    Option Buffer := do
  guard (cast big job)
  match r.length s.size with
  | none => if caught then some s else none
  | some n =>
    guard (decide (caught = false))
    execute r s n (← plan big n job)

inductive Result (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (job : Job) : Objects.Completion V → Buffer → Block → Prop where
  | rejected : validate r e b = .typeError → Result r s e le b job .typeError s b
  | returned : validate r e b = .normal (r.record e b) →
      (r.record e b).length = some n →
      Planned r e b n job motion → Executed r s e le b n t d motion →
      Result r s e le b job (.normal (.object owner)) t d

structure Invoked (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (job : Job) (caught : Bool) (t : Buffer) (d : Block) : Prop where
  method : Selected e job
  argument : Argument e job
  ran : Result r s e le b job (outcome caught) t d
  stored : Image e le t d

theorem invoked {s t : Buffer} {b : Block} {e : Element} {le : Bool}
    {r : Region} {job : Job} {caught : Bool} (image : Image e le s b)
    (ok : invoke (format e).big r s job caught = some t) :
    ∃ d, Invoked r s e le b job caught t d := by
  obtain ⟨_,given,done⟩ := unpack ok
  have arg := argument (e:=e) (job:=job) (guarded given)
  cases size : r.length s.size with
  | none =>
    rw [size] at done
    cases caught with
    | false => cases done
    | true => cases done;exact ⟨b,selected e job,arg,.rejected (rejected image size),image⟩
  | some n =>
    rw [size] at done
    obtain ⟨_,yes,rest⟩ := unpack done
    have normal := of_decide_eq_true (guarded yes)
    subst caught
    obtain ⟨motion,capture,change⟩ := unpack rest
    obtain ⟨gate,dim⟩ := validated image size
    have p := planned dim capture
    obtain ⟨d,effect,stored⟩ := executed image size p change
    exact ⟨d,selected e job,arg,.returned gate dim p effect,stored⟩
end JsProof.Test262.TypedRABBatch
