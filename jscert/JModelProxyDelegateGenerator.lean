import JModelProxyDelegateList
import JModelProxyDelegateDense
import FlowArrayFromDrive
import FlowArrayFromArray

/-! Generator delegation and the subsequent Array.from consumer
share the generator activation. Execution is at the given frame
budget, and a normal result requires a completed generator. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
open Objects.Iteration
open Flow.FromPlan (Port Models Bounded bounded_iff arrayTarget arrayDefine arrayLength)

def generatorPort : Port State where
  length _ := .blocked "generator cannot use array-like path"
  construct c size := if c = .object baseId then arrayTarget arrayProto size
    else .blocked "unknown constructor"
  define := arrayDefine
  finish := arrayLength

theorem generator_steps : Models generatorPort copyOps := by
  constructor
  · intro _ _; rfl
  · intro c size h
    dsimp only [generatorPort,copyOps]
    by_cases built : c = .object baseId
    · rw [ite_eq_left built,ite_eq_left built];exact Flow.FromPlan.array_target _ _ _
    · rw [ite_eq_right built,ite_eq_right built]; rfl
  · exact Flow.FromPlan.array_define
  · exact Flow.FromPlan.array_length

def Consumed (h : Memory) (arg n : Nat) (xs : List V) :=
  ∃ g u out i, Reflected startGen (.object contextId) [num arg] h (.object g) u ∧
    Bounded generatorPort (consumer g) copyOps 28 u .start out ∧
    ArrayFrom.Runs (consumer g) copyOps u .start out ∧
    out.status = .normal (.object i) ∧ completed out.heap.extra = true ∧
    Dense out.heap i n xs

theorem consumed {arg n xs} : Consumed h arg n xs ↔ gather h arg n = some xs := by
  unfold gather
  constructor
  · rintro ⟨g,u,out,i,call,drive,_,result,done,observed⟩
    refine repack (reflects.mp call) (repack ((bounded_iff generator_steps).mp drive) ?_)
    rw [result]
    exact repack (x:=()) (by rw [guard,ite_eq_left done];rfl) (reads.mp observed)
  · intro proof
    obtain ⟨⟨s,u⟩,call,tail⟩ := unpack proof
    cases s with
    | normal item =>
      cases item with
      | object g =>
        obtain ⟨out,drive,rest⟩ := unpack tail
        cases status : out.status with
        | normal result =>
          cases result with
          | object i =>
            rw [status] at rest
            obtain ⟨_,done,checked⟩ := unpack rest
            exact ⟨g,u,out,i,reflects.mpr call,(bounded_iff generator_steps).mpr drive,
              ArrayFrom.sound drive,status,guarded done,reads.mpr checked⟩
          | _ => rw [status] at rest; cases rest
        | _ => rw [status] at rest; cases rest
      | _ => cases tail
    | _ => cases tail

end JsProof.JSCert.Registered.ProxyDelegated
