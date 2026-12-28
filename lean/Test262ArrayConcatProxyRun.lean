import Test262ArrayConcatProxyBindings

/-!
Preserve the state between statements. Each checked assertion has an
execution in its own intermediate registry and memory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)

def run (a : Registry) (h : Memory) : Program → Option Memory
  | [] => some h
  | task :: todo => do
    let (b,t) ← step a h task
    run b t todo

inductive Steps : Registry → Memory → Program → Memory → Prop where
  | stop : Steps a h [] h
  | more : Effect a h b t task → Steps b t todo z → Steps a h (task::todo) z

variable {a : Registry} {h z : Memory} {p : Program}

theorem ran (ok : run a h p = some z) : Steps a h p z := by
  induction p generalizing a h with
  | nil => cases ok;exact .stop
  | cons task todo ih =>
    obtain ⟨⟨b,t⟩,head,tail⟩ := unpack ok
    exact .more (effect head) (ih tail)

theorem each {c goal} (steps : Steps a h p z) (site : Action.check c goal ∈ p) :
    ∃ reg before after, Observation reg before c goal after := by
  induction steps with
  | stop => cases site
  | more head _ ih =>
    rcases List.mem_cons.mp site with eq | later
    · cases eq;exact ⟨_,_,_,head.2⟩
    · exact ih later

def hasTest : Program → Bool
  | [] => false
  | .check .. :: _ => true
  | _ :: todo => hasTest todo

theorem witness (ok : hasTest p = true) : ∃ c goal, Action.check c goal ∈ p := by
  induction p with
  | nil => cases ok
  | cons task todo ih =>
    cases task with
    | check c goal => exact ⟨c,goal,.head _⟩
    | _ =>
      obtain ⟨c,goal,seen⟩ := ih ok
      exact ⟨c,goal,.tail _ seen⟩
end JsProof.Test262.ArrayConcatProxy
