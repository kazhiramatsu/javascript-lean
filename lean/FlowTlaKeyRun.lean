import FlowTlaKeyStep

/-! Only the last assertion may reach a mismatch. A failing comparison
blocks a longer suffix. The heap updated by one observer is used by
the next base lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaKeyComposition
open ModuleAwaitKeys (number event result Awaited Suspensions)
open ModuleAwait (Clock)
open Flow (Runs)
open Values
open Classes
open Classes.WithComputed (State Stage Item Subject Assertion Receiver Access)
open Classes.ComputedFlow (Queue world)
open ModuleAwaitKeys (named Accessed Driver)
open Flow.Linear.Pair (left right left_then right_then left_iff right_iff)

def testing : List Assertion → Action Bool
  | [] => .done true
  | a :: rest => (access a).bind fun v =>
    if Harness.same v a.expected.datum then testing rest
    else if rest.isEmpty then .done false else .blocked "premature mismatch"

def naming (subject : Subject) (checks : List Assertion) : List Item → Queue → Action Bool
  | [],q => (right (ComputedFlow.finish q subject)).bind fun _ => testing checks
  | i :: is,q => (install q i).bind (naming subject checks is)

variable {s t : State} {c d : Clock} {verdict : Bool}
  {subject : Subject} {checks tests : List Assertion} {q : Queue} {items : List Item}

theorem testing_iff :
    Runs machine (testing tests) (c,s) verdict (d,t) ↔
    Driver subject checks c (.testing s tests) d t verdict := by
  induction tests generalizing s c with
  | nil =>
    rw [testing]
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; exact .done
  | cons a rest ih =>
    rw [testing,Runs.bind_iff]
    constructor
    · rintro ⟨v,⟨mid,u⟩,hit,tail⟩
      obtain ⟨n,step,read⟩ := access_iff.mp hit
      by_cases same : Harness.same v a.expected.datum = true
      · rw [ite_eq_left same] at tail
        exact .testing step read (.sameValue same) (ih.mp tail)
      · rw [ite_eq_right same] at tail
        cases rest with
        | cons => cases tail
        | nil =>
          cases tail
          exact .mismatch step read (fun eq => same ((Harness.same_iff _ _).mpr eq))
    · intro h
      cases h with
      | testing step read agree tail =>
        cases agree with
        | sameValue same =>
          refine ⟨_,(_,_),access_iff.mpr ⟨_,step,read⟩,?_⟩
          rw [ite_eq_left same]; exact ih.mpr tail
      | mismatch step read diff =>
        refine ⟨_,(_,_),access_iff.mpr ⟨_,step,read⟩,?_⟩
        rw [ite_eq_right (fun eq => diff ((Harness.same_iff _ _).mp eq))]; exact .done

theorem naming_iff :
    Runs machine (naming subject checks items q) (c,s) verdict (d,t) ↔
    Driver subject checks c (.naming (q.stage s) items) d t verdict := by
  induction items generalizing s c q with
  | nil =>
    rw [naming,right_then]
    constructor
    · rintro ⟨⟨⟩,u,built,body⟩
      obtain ⟨heap,global⟩ := ComputedFlow.finish_iff.mp built
      exact .built (s := u) heap global.symm (testing_iff.mp body)
    · intro h
      cases h with
      | built heap global body =>
        exact ⟨(),_,ComputedFlow.finish_iff.mpr ⟨heap,global.symm⟩,testing_iff.mpr body⟩
  | cons i tail ih =>
    rw [naming,Runs.bind_iff]
    constructor
    · rintro ⟨y,⟨mid,u⟩,hit,rest⟩
      obtain ⟨n,step,done⟩ := install_iff.mp hit
      exact .naming step done (ih.mp rest)
    · intro h
      cases h with
      | @naming _ _ _ _ _ stage _ _ _ _ step done rest =>
        exact ⟨Queue.ofStage stage,(_,world stage),install_iff.mpr ⟨_,step,done⟩,ih.mpr rest⟩

end JsProof.Test262.TlaKeyComposition
