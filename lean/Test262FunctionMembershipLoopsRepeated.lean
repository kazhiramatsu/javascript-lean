import Test262FunctionMembershipLoopsGroup

/-! Walking the same dense array again uses a fresh iterator and the same element identities. Result allocations are local and unobservable in the body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

open Iteration.Indexed

def Drained :=
  ∃ z, Collected (plain ⟨0,12⟩) (start four 19 .value) members z ∧
    z.heap.node 19 = some listNode ∧ z.cursor.source = none

theorem drained : Drained :=
  Literal.dense ⟨0,12⟩ (h:=four) (a:=19) (xs:=members) (by rfl') (by decide)

inductive PerMember (answer : Bool) : List V → Prop where
  | done : PerMember answer []
  | step : Match i answer → PerMember answer xs → PerMember answer (.object i::xs)

def Round (answer : Bool) := Drained ∧ PerMember answer members

theorem round_all : Round true := by
  refine ⟨drained,.step ?_ (.step ?_ (.step ?_ (.step ?_ .done)))⟩
  all_goals exact ⟨get_iff.mpr rfl,RelationOrder.InstanceOps.run_iff.mp (by rfl')⟩

def GroupChecks (n : Nat) (first later : Bool) :=
  Filled ∧ Round first ∧ Many n (Round later)

theorem groupChecks {n} (small : n ≤ Arrays.maxLength) : GroupChecks n true true :=
  ⟨filled,round_all,many small round_all⟩

end JsProof.Test262.FunctionMembershipLoops
