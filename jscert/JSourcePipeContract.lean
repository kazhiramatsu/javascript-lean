import JSourcePipeTable

/-!
A guarded call uses the declaration selected by name and the contract
at precisely that address. Both the parsed command list and its
inferred precondition and postcondition are preserved by local naming.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}

theorem satisfies (m : Flow.Module) (cs : Flow.Contracts) (p : Package) (i : Nat) :
    Flow.Satisfies m cs (decl i p) (contract i p) := by
  refine ⟨rfl,Param.live m (Param.form p.cmds),?_⟩
  exact (Param.body_contract m cs p.cmds (contract i p)).mpr
    (fun _ _ _ _ => ⟨rfl,rfl⟩)

theorem checks (m : Flow.Module) (cs : Flow.Contracts) (ps : List Package) (i : Nat) :
    Flow.Checks m cs (functions i ps) (contracts i ps) := by
  induction ps generalizing i with
  | nil => exact .nil
  | cons p more ih => exact .cons (satisfies m cs p i) (ih (i+1))

theorem verified (nonempty : ps ≠ []) :
    Flow.Verified (functions 0 ps) (contracts 0 ps) := by
  refine ⟨?_,(names ps 0).symm ▸ distinct ps 0,checks _ _ _ _⟩
  cases ps with
  | nil => exact (nonempty rfl).elim
  | cons => intro eq; cases eq

theorem Row.policy (row : Row m cs i p) (subject : Flow.Val) (args : List Flow.Val) (s : Flow.World) :
    Flow.wp (Flow.guarded m cs) (.send (.invoke (i+1) subject args))
      ((contract i p).ensures s subject args) s :=
  (satisfies m cs p i).invoke row.code row.spec trivial

theorem Row.correct (row : Row m cs i p) (subject : Flow.Val) (args : List Flow.Val) (s : Flow.World) :
    Flow.CorrectCall m cs (i+1) s subject args (contract i p) :=
  Flow.CorrectCall.of_wp (row.policy subject args s)

theorem Row.run (row : Row m cs i p) (subject : Flow.Val) (args : List Flow.Val) (s : Flow.World) :
    Flow.Runs (Flow.guarded m cs) (Flow.call m (label i) args subject) s
      (.ok (Param.result p.cmds args)) s := by
  obtain ⟨out,t,run,⟨value,heap⟩,frames,receiver⟩ := row.policy subject args s
  have same : t = s := by
    cases s
    cases t
    exact congr (congr (congrArg Flow.World.mk heap) frames) receiver
  subst t
  rw [Flow.call,row.name]
  exact value ▸ run

theorem Row.original (row : Row m cs i p) (subject : Flow.Val) (args : List Flow.Val)
    (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (Flow.guarded m cs) (Flow.call m (label i) args subject) s q t ↔
    Flow.Runs (Flow.system (Param.program p.cmds)) (Flow.call (Param.program p.cmds) "run" args subject)
      s q t := by
  have actual := row.run subject args s
  refine Iff.trans ?_ (DefaultCall.call_iff p.cmds args subject s t q).symm
  exact ⟨fun run => run.deterministic actual,fun eq => by rw [eq.1,eq.2]; exact actual⟩

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.satisfies
#print axioms JsProof.JSCert.Source.Pipe.checks
#print axioms JsProof.JSCert.Source.Pipe.verified
#print axioms JsProof.JSCert.Source.Pipe.Row.policy
#print axioms JsProof.JSCert.Source.Pipe.Row.correct
#print axioms JsProof.JSCert.Source.Pipe.Row.run
#print axioms JsProof.JSCert.Source.Pipe.Row.original
