import FlowClassRegExpTurnRun

/-! Split the VM at an arbitrary request boundary. Both the intermediate
    heap and the generator phase become inputs to the second segment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.TurnFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpSteps.StepFlow (Schedule front)
open RegExpExec (Phase)
open StringScripts (World State)
open StringScripts.StringFlow (V Code)
variable {A : Type} {phase : Phase} {h t : World} {x : A} {r : Reply}
  {xs ys : List A} {p : Schedule}

variable {turn : Turn A} {finish : Phase → Bool}

theorem append (ok : Consistent turn) :
    Trace turn finish p phase h (xs ++ ys) t ↔
      ∃ next u, Trace turn (fun a => decide (a = next)) p phase h xs u ∧
        Trace turn finish (p.drop xs.length) next u ys t := by
  induction xs generalizing p phase h with
  | nil =>
    constructor
    · intro run
      exact ⟨phase,h,empty.mpr ⟨decide_eq_true rfl,rfl⟩,run⟩
    rintro ⟨next,_,mid,last⟩
    obtain ⟨eq,rfl⟩ := empty.mp mid
    cases of_decide_eq_true eq
    exact last
  | cons x xs ih =>
    have shift : p.drop (xs.length + 1) = p.tail.drop xs.length := by
      cases p with
      | nil => exact (List.drop_nil ..).symm
      | cons => rfl
    rw [List.cons_append,cons ok,List.length_cons,shift]
    constructor
    · rintro ⟨r,step,rest⟩
      obtain ⟨next,u,middle,last⟩ := ih.mp rest
      exact ⟨next,u,(cons ok).mpr ⟨r,step,middle⟩,last⟩
    rintro ⟨next,u,middle,last⟩
    obtain ⟨r,step,rest⟩ := (cons ok).mp middle
    exact ⟨r,step,ih.mpr ⟨next,u,rest,last⟩⟩

end JsProof.Test262.RegExpActions.TurnFlow
