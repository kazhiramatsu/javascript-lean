import Test262ArrayConcatProtoConcat

/-!
Carry the same state through writes, argument evaluations and explicit
deletions. The final prototype must equal its initial projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

def step (kind : Kind) (h : Memory) : Step → Option Memory
  | .write r d => r.write kind h d
  | .erase r => r.erase kind h
  | .test c => c.run kind h

def Effect (kind : Kind) (h t : Memory) : Step → Prop
  | .write r d => r.Resolved kind h ∧ r.slot.Updated h (r.target kind) d t
  | .erase r => r.Resolved kind h ∧ Deletion.Removed h (r.target kind) r.slot.key (.normal true,t)
  | .test c => c.Holds kind h t

theorem effect {k h t s} (ok : step k h s = some t) : Effect k h t s := by
  cases s with
  | write => exact wrote ok
  | erase => exact erased ok
  | test => exact tested ok

def exec (k : Kind) (h : Memory) : List Step → Option Memory
  | [] => some h
  | x::xs => do exec k (← step k h x) xs

inductive Steps (k : Kind) : Memory → List Step → Memory → Prop
  | stop : Steps k h [] h
  | more : Effect k h t x → Steps k t xs z → Steps k h (x::xs) z

theorem executed {k h xs z} (ok : exec k h xs = some z) : Steps k h xs z := by
  induction xs generalizing h with
  | nil => cases ok;exact .stop
  | cons _ _ ih =>
    obtain ⟨_,doStep,ok⟩ := unpack ok
    exact .more (effect doStep) (ih ok)

theorem each {k h xs z c} (ok : Steps k h xs z) (site : Step.test c ∈ xs) :
    ∃ u v, c.Holds k u v := by
  induction ok with
  | stop => cases site
  | more first _ ih =>
    rcases List.mem_cons.mp site with eq | tail
    · cases eq;exact ⟨_,_,first⟩
    · exact ih tail

def hasTest : List Step → Bool
  | [] => false
  | .test .. :: _ => true
  | _::xs => hasTest xs

theorem witness {xs} (ok : hasTest xs = true) : ∃ c, Step.test c ∈ xs := by
  induction xs with
  | nil => cases ok
  | cons first rest ih =>
    cases first with
    | test c => exact ⟨c,.head _⟩
    | _ =>
      obtain ⟨_,member⟩ := ih ok
      exact ⟨_,.tail _ member⟩
end JsProof.Test262.ArrayConcatProto
