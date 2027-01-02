import JModelKeyOperandConvert

/-!
Prove the observations in both directions. Each check runs on the
same post-call heap, including marker writes made by key conversion.
An own-property test needs the expected inherited helper as well.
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

variable {tests : List KeyOperand.Test} {test : KeyOperand.Test} {expects : Bool}

theorem observes : observe h ans test = true ↔ Holds h ans test := by
  refine ⟨KeyOperand.holds,?_⟩
  intro ok
  cases test with
  | marker => exact decide_eq_true ok
  | defined =>
    obtain ⟨_,rfl⟩ := ok
    rfl
  | value =>
    obtain ⟨_,rfl,hit⟩ := ok
    exact decide_eq_true hit
  | owns x k =>
    obtain ⟨i,o,d,known,node,helper,own⟩ := ok
    simp only [observe,known,node,helper,own,decide_true,Bool.true_and]
    rfl

def guardTest (ans : KeyOperand.Answer) (test : KeyOperand.Test) : Code KeyOperand.World Unit :=
  .read fun h => insist (observe h ans test) (.done ())

theorem guarded :
    Flow.Runs machine (guardTest ans test) h () t ↔ Holds h ans test ∧ h = t := by
  rw [guardTest,Flow.Runs.read_iff,insisting,observes,Flow.Runs.done_iff,and_iff_right rfl]

theorem inspected :
    Flow.Runs machine (Flow.Series.compile (guardTest ans) tests) h () t ↔
    (∀ x ∈ tests, Holds h ans x) ∧ h = t := by
  induction tests with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨(fun _ bad => by cases bad),eq⟩,And.right⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,head,tail⟩
      obtain ⟨first,rfl⟩ := guarded.mp head
      obtain ⟨others,last⟩ := ih.mp tail
      refine ⟨fun y mem => ?_,last⟩
      cases mem with
      | head => exact first
      | tail _ rest => exact others y rest
    · rintro ⟨all,last⟩
      exact ⟨h,guarded.mpr ⟨all x (.head _),rfl⟩,
        ih.mpr ⟨fun y mem => all y (.tail x mem),last⟩⟩

theorem answer : agrees expects ans = true ↔ OutcomeOK expects ans := by
  cases ans <;> simp only [agrees,OutcomeOK,Bool.not_eq_true',Bool.false_eq_true]

end JsProof.JSCert.Registered.KeyArgument
