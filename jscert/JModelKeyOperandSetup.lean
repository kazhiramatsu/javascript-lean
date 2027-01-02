import Test262KeyOperand
import JModelAsyncMachine
import FlowClassLinearGuard

/-!
Evaluate the target and key argument before allocating the descriptor
literal. The later conversion may call a user callback or throw. It
always starts with the argument allocations already installed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyArgument
open Test262 Test262.KeyOperand
open Objects (ObjectId Heap Key)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
variable {h t u : KeyOperand.World} {xs ys : List KeyOperand.Setup}
  {i j : ObjectId} {k : Key} {x : KeyOperand.V} {c : KeyOperand.Call}
  {req : KeyOperand.Request} {ans : KeyOperand.Answer}
  {p : KeyOperand.Program} {strict : Bool} {src : String}

def step (x : KeyOperand.Setup) : Code KeyOperand.World Unit :=
  AsyncMachine.modify fun h => initializeOne h x

def Configured (h : KeyOperand.World) (xs : List KeyOperand.Setup) (t : KeyOperand.World) :=
  Ends (Flow.Series.compile step xs) h () t

theorem configured : Configured h xs t ↔ build h xs = some t := by
  rw [Configured,AsyncMachine.relation]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty,build]
    exact ⟨congrArg some,Option.some.inj⟩
  | cons x xs ih =>
    rw [Flow.Series.cons,build,Option.bind_eq_bind,Objects.Assign.bind_some_iff]
    exact exists_congr fun _ =>
      and_congr (AsyncMachine.relation.symm.trans AsyncMachine.modify_iff) ih

theorem append :
    Configured h (xs ++ ys) t ↔ ∃ u, Configured h xs u ∧ Configured u ys t :=
  Flow.Series.trace_append

def arguments (req : KeyOperand.Request) : Code KeyOperand.World KeyOperand.Call :=
  .read fun h =>
    fetch (h.extra.data.lookup req.target) fun i =>
      fetch (operand h req.arg) fun x =>
        match req.method with
        | .read => .done ⟨h,i,x,none⟩
        | .define =>
          let (j,t) := h.allocate (empty proto)
          .write t (.done ⟨t,i,x,some j⟩)

theorem prepared :
    Ends (arguments req) h c t ↔ prepare h req = some c ∧ c.heap = t := by
  rw [AsyncMachine.relation,arguments,Flow.Runs.read_iff,fetching,prepare]
  constructor
  · rintro ⟨i,base,tail⟩
    obtain ⟨x,key,run⟩ := fetching.mp tail
    refine ⟨?_,?_⟩
    · refine Objects.Assign.bind_some_iff.mpr ⟨_,base,Objects.Assign.bind_some_iff.mpr ⟨_,key,?_⟩⟩
      cases kind : req.method <;> rw [kind] at run
      · exact congrArg some (Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp run)).1
      · exact congrArg some (Flow.Runs.done_iff.mp run).1
    · cases kind : req.method <;> rw [kind] at run
      · obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp run); rfl
      · obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp run; rfl
  · rintro ⟨ok,rfl⟩
    obtain ⟨i,base,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨x,key,done⟩ := Objects.Assign.bind_some_iff.mp rest
    refine ⟨_,base,fetching.mpr ⟨_,key,?_⟩⟩
    cases kind : req.method <;> rw [kind] at done <;> cases done
    · exact .write .done
    · exact .done

end JsProof.JSCert.Registered.KeyArgument
