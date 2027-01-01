import FlowClassYieldTest

/-!
Each yielded number is an output to the driver. The resumed value used as
the property key is undefined. The proof never assumes that two distinct
natural numbers must have distinct binary64 representations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.YieldFlow
open Values Objects YieldKeys
open WithComputed (State Stage Item Assertion Subject)
open ComputedFlow (Queue ScriptStep)
open Flow (Runs)

def naming (subject : Subject) (checks : List Assertion) :
    Queue → List Item → List Nat → Task Outputs
  | q,[],ns =>
    (lifted (ComputedFlow.finish q subject)).bind fun _ => testing checks ns
  | _,_::_,[] => .blocked "missing suspension for computed name"
  | q,item::rest,n::ns => offer n
    ((lifted (ComputedFlow.element q item)).bind fun y => naming subject checks y rest ns)

variable {s t : State} {out : Outputs} {items : List Item} {checks : List Assertion}
  {ns : List Nat} {subject : Subject} {q : Queue}

theorem next_iff {next : Stage} {i : Item} :
    Runs ComputedFlow.machine (ComputedFlow.element q i) s
      (Queue.ofStage next) (ComputedFlow.world next) ↔
        (q.stage s).step i = some next :=
  ComputedFlow.element_iff

theorem naming_iff (keys : items.all (fun i => decide (i.key = YieldKeys.key)) = true) :
    Runs machine (naming subject checks q items ns) s out t ↔ out = replies ns ∧
      Driver subject checks (.naming (q.stage s) items) (replies ns) t := by
  induction items generalizing q s out ns with
  | nil =>
    rw [naming,lifted_bind]
    constructor
    · rintro ⟨⟨⟩,_,finished,rest⟩
      obtain ⟨ready,global⟩ := ComputedFlow.finish_iff.mp finished
      obtain ⟨eq,tests⟩ := (testing_iff (subject := subject) (checks := checks)).mp rest
      exact ⟨eq,.built ready global.symm tests⟩
    · rintro ⟨eq,driver⟩
      cases driver with
      | built ready global tests =>
        exact ⟨(),_,ComputedFlow.finish_iff.mpr ⟨ready,global.symm⟩,testing_iff.mpr ⟨eq,tests⟩⟩
  | cons item rest ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at keys
    cases ns with
    | nil =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad⟩; cases bad
    | cons n ns =>
      rw [naming,offer_iff]
      constructor
      · rintro ⟨tail,more,rfl⟩
        obtain ⟨_,_,step,more⟩ := lifted_bind.mp more
        obtain ⟨rfl,driver⟩ := (ih keys.2).mp more
        exact ⟨rfl,.naming (key_resumes keys.1) (ComputedFlow.element_iff.mp step) driver⟩
      · rintro ⟨rfl,driver⟩
        generalize eq : replies (n::ns) = results at driver
        cases driver with
        | naming _ step more =>
          have tail := (List.cons.inj eq).2
          rw [← tail] at more
          exact ⟨replies ns,lifted_bind.mpr
            ⟨_,_,next_iff.mpr step,
              (ih keys.2).mpr ⟨rfl,more⟩⟩,eq.symm⟩

theorem resume_names {stage : Stage}
    (run : Driver subject checks (.naming stage items) out t) : ∃ y u mid,
      Runs ComputedFlow.machine
        (ComputedFlow.members (Queue.ofStage stage) items) (ComputedFlow.world stage) y u ∧
      Runs ComputedFlow.machine (ComputedFlow.finish y subject) u () mid ∧
      Runs ComputedFlow.machine (ComputedFlow.sequence checks) mid () t := by
  induction items generalizing stage out with
  | nil =>
    cases run with
    | built ready global tests =>
      exact ⟨_,_,_,.done,ComputedFlow.finish_iff.mpr ⟨ready,global.symm⟩,resume_tests tests⟩
  | cons item rest ih =>
    cases run with
    | naming _ step more =>
      obtain ⟨_,_,_,ran,finish,tests⟩ := ih more
      exact ⟨_,_,_,Runs.bind_iff.mpr
        ⟨_,_,next_iff.mpr step,ran⟩,finish,tests⟩

end JsProof.Test262.Classes.YieldFlow
