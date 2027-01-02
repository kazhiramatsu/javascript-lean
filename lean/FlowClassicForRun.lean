import FlowClassicForStep

/-!
An unbounded VM execution returns the exact number of head tests, the
phase and completion, preserving the last state even on abrupt exit.
The machine may be resumed after any prefix. Neither this execution
nor its equivalence proof assumes the existence of a finite bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear (Code effect sequence)
open ClassicFor (Phase Loop Final Next)
open ForOf (Exit Fault Scalar)
variable {S A : Type}
variable {a : Actions S} {m : Loop S} {labels : List String}
  {s t u : S} {q : Head} {prior : Scalar} {n k : Nat} {r : Final S}


open Flow.LinearRecurrence (Path resume)

theorem lifted (h : Models a m) {p : Next S} (tr : ClassicFor.Trace m labels n p r) :
    Flow.LinearRecurrence.Path (step a labels) (split p).1 (split p).2 n (r.phase,r.exit) r.state := by
  induction tr with
  | done => exact .done
  | @next prior s next n r tick _ ih =>
    exact .next ((step_eq h labels prior s).trans
      (congrArg (fun q => some (split q)) tick.evaluate)) ih

theorem projected (h : Models a m) {out : Answer}
    (tr : Flow.LinearRecurrence.Path (step a labels) q s n out t) :
    ClassicFor.Trace m labels n (join q s) ⟨out.1,out.2,t⟩ := by
  induction tr with
  | done => exact .done
  | next hit _ ih => exact .next ((step_iff h).mp hit) ih

theorem path_iff (h : Models a m) :
    Flow.LinearRecurrence.Path (step a labels) q s n (r.phase,r.exit) r.state ↔
      ClassicFor.Trace m labels n (join q s) r := by
  refine ⟨fun tr => projected h tr,?_⟩
  intro tr
  have path := lifted h tr
  rw [split_join] at path
  exact path

abbrev Execution (a : Actions S) (labels : List String) (n : Nat) (s : S) (r : Final S) :=
  Flow.LinearRecurrence.Trace (step a labels) (Flow.LinearRecurrence.start (enter a))
    s n (r.phase,r.exit) r.state

theorem execution_iff (h : Models a m) :
    Execution a labels n s r ↔ ClassicFor.Execution m labels n s r := by
  rw [Execution,Flow.LinearRecurrence.start_iff]
  constructor
  · rintro ⟨q,u,hit,path⟩
    exact ⟨_,(enter_iff h).mp hit,(path_iff h).mp path⟩
  · rintro ⟨p,begin,tr⟩
    exact ⟨_,_,(enter_eq h s).trans
      (congrArg (fun q => some (split q)) (ClassicFor.begin_iff.mpr begin)),lifted h tr⟩

theorem unique {b : Actions S} {other : Final S} (one : Models a m) (two : Models b m)
    (x : Execution a labels n s r) (y : Execution b labels k s other) :
    n = k ∧ r = other :=
  ((execution_iff one).mp x).deterministic ((execution_iff two).mp y)

theorem budget (h : Models a m) (x : Execution a labels n s r) (k : Nat) :
    (ClassicFor.run m labels k s = some r ↔ n ≤ k) ∧
    (ClassicFor.run m labels k s = none ↔ k < n) :=
  ((execution_iff h).mp x).exact k

theorem bounded (h : Models a m) :
    ClassicFor.run m labels k s = some r ↔ ∃ n, n ≤ k ∧ Execution a labels n s r := by
  rw [ClassicFor.run_iff]
  exact exists_congr fun _ => and_congr Iff.rfl (execution_iff h).symm

def heads (a : Actions S) (labels : List String) (n : Nat) : Code S Head :=
  (enter a).bind (Flow.LinearRecurrence.prefixCode (step a labels) n)

theorem heads_iff :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (heads a labels n) s)
      (Flow.VM.start (.done (.inl (r.phase,r.exit))) r.state) ↔
    Execution a labels n s r := Flow.LinearRecurrence.start_linear.symm

theorem cut :
    Execution a labels (n+k) s r ↔
      ∃ decision u, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (heads a labels n) s)
        (Flow.VM.start (.done decision) u) ∧
        Flow.LinearRecurrence.Trace (step a labels) (resume decision) u k (r.phase,r.exit) r.state := by
  rw [Execution,Flow.LinearRecurrence.start_iff]
  constructor
  · rintro ⟨q,v,init,path⟩
    obtain ⟨decision,u,front,endRun⟩ :=
      Flow.LinearRecurrence.cut.mp (Flow.LinearRecurrence.resume_iff.mpr path)
    exact ⟨decision,u,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨q,v,Flow.Linear.runs_iff.mpr init,Flow.VM.execution_iff.mp front⟩),endRun⟩
  · rintro ⟨decision,u,front,endRun⟩
    obtain ⟨q,v,init,prefixRun⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp front)
    exact ⟨q,v,Flow.Linear.runs_iff.mp init,Flow.LinearRecurrence.resume_iff.mp
      (Flow.LinearRecurrence.cut.mpr
        ⟨decision,u,Flow.VM.execution_iff.mpr prefixRun,endRun⟩)⟩

end JsProof.Test262.ClassicForComposition
