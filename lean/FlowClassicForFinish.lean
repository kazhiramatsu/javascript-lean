import FlowClassicForRun
import FlowAnnexEvalCells

/-!
Deliver a completed loop to a continuation. A live head at the exact
cut has no completed result. The continuation can inspect both the
phase and exit and may change the last heap before returning.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicFor (Final)
variable {S A : Type} {a : Actions S} {labels : List String} {n : Nat}
  {s t : S} {r : Final S}


def finishAt (a : Actions S) (labels : List String) (n : Nat) : Code S Answer :=
  (heads a labels n).bind fun
    | .inl out => .done out
    | .inr _ => .blocked "loop still running"

theorem finish_iff :
    Trace (finishAt a labels n) s (r.phase,r.exit) r.state ↔ Execution a labels n s r := by
  rw [finishAt,bind_iff]
  constructor
  · rintro ⟨q,u,front,last⟩
    cases q with
    | inl out =>
      obtain ⟨rfl,rfl⟩ := done_iff.mp last
      exact heads_iff.mp front
    | inr prior =>
      rw [Trace,trace_iff] at last
      cases last
  · exact fun tr => ⟨_,_,heads_iff.mpr tr,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem finish_eq {m : ClassicFor.Loop S} (model : Models a m) :
    Trace (finishAt a labels n) s (r.phase,r.exit) r.state ↔ ClassicFor.Execution m labels n s r :=
  finish_iff.trans (execution_iff model)

theorem continue_iff {k : Answer → Code S A} {value : A} :
    Trace ((finishAt a labels n).bind k) s value t ↔
      ∃ r, Execution a labels n s r ∧ Trace (k (r.phase,r.exit)) r.state value t := by
  rw [bind_iff]
  constructor
  · rintro ⟨⟨phase,exit⟩,u,front,last⟩
    exact ⟨⟨phase,exit,u⟩,finish_iff.mp front,last⟩
  · rintro ⟨r,front,last⟩
    exact ⟨_,_,finish_iff.mpr front,last⟩

end JsProof.Test262.ClassicForComposition
