import FlowTypedSetDetachPort
import FlowTypedTransferResume
import FlowTypedCtorNewData

/-! A pre-detached destination is tested twice. The second call starts
on the first rejection's heap. In the other scenarios there is exactly
one attempt, including the offset conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetachComposition
open TypedSetDetach
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetDetach.Program} {k : Family}
  {f : Factory} {e : Element} {z : End State}
open TypedTransferPlans (run ready observe_iff resume_iff before_iff)
open TypedCtorNewComposition (expect expect_iff)
open Objects.TypedArrays.Transfer (Runs)

def check (p : TypedSetDetach.Program) (z : End State) := expect (Rejected p z)

def again (p : TypedSetDetach.Program) (z : End State) (n : Nat) : Code Unit Unit :=
  if p.moment = .before then
    (run port p.again.context (ops p) z.heap .start n).bind (check p)
  else .done ()

theorem again_iff :
    ready (again p z) ↔
      (p.moment = .before → ∃ t, Runs p.again.context (ops p) z.heap .start t ∧ Rejected p t) := by
  unfold ready
  by_cases before : p.moment = .before
  · refine (TypedSequencePlans.eventual_iff (Q:=fun n => Trace ((run port p.again.context
      (ops p) z.heap .start n).bind (check p)) () () ()) (fun n => by rw [again,ite_eq_left before])).trans ?_
    rw [observe_iff (models p)]
    constructor
    · rintro ⟨t,run,ok⟩ _
      exact ⟨t,run,expect_iff.mp ok⟩
    · intro all
      obtain ⟨t,run,ok⟩ := all before
      exact ⟨t,run,expect_iff.mpr ok⟩
  · refine ⟨fun _ bad => False.elim (before bad),fun _ => ⟨0,?_⟩⟩
    intro n _
    rw [again,ite_eq_right before]; exact .refl

def finish (p : TypedSetDetach.Program) (n : Nat) (z : End State) : Code Unit Unit :=
  (check p z).bind fun _ => again p z n

def execute (p : TypedSetDetach.Program) (n : Nat) :=
  (run port p.start.context (ops p) (initial p) .start n).bind (finish p n)

theorem completed_iff : ready (execute p) ↔ Completed p := by
  unfold ready execute
  rw [resume_iff (models p),Completed]
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  unfold finish
  rw [before_iff]
  exact and_congr expect_iff again_iff

theorem no_getter (ok : ready (execute p)) :
    ∃ z, Flow.TypedTransfer.Execution port p.start.context (ops p) (initial p) .start z ∧
      z.phase = p.phase ∧ z.heap.extra.accessed = false ∧ z.heap.extra.count = p.calls ∧
      (p.moment = .before → ∃ t,
        Flow.TypedTransfer.Execution port p.again.context (ops p) z.heap .start t ∧
        t.status = .typeError ∧ t.heap.extra.accessed = false) := by
  obtain ⟨z,ran,rejected,again⟩ := completed_iff.mp ok
  refine ⟨z,(Flow.TypedTransfer.execution_iff (models p)).mpr ran,rejected.2.1,?_,?_,?_⟩
  · rw [rejected.2.2]
  · rw [rejected.2.2]
  · intro before
    obtain ⟨t,r,checks⟩ := again before
    exact ⟨t,(Flow.TypedTransfer.execution_iff (models p)).mpr r,checks.1,
      by rw [checks.2.2]⟩

end JsProof.Test262.TypedSetDetachComposition
