import JSourcePipelineForm

/-!
The normalized form characterizes all outcomes of the guarded and plain
Flow executions. Each side still invokes its own named declarations.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def run (ps : List Package) (subject x : Flow.Val) :=
  Pipe.program (Pipe.functions 0 ps) subject 0 ps.length x

def machine (ps : List Package) (checked : Bool) :=
  if checked then Flow.guarded (Pipe.functions 0 ps) (Pipe.contracts 0 ps)
  else Flow.system (Pipe.functions 0 ps)

theorem run_iff (ps : List Package) (checked : Bool) (subject x : Flow.Val)
    (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (machine ps checked) (run ps subject x) s q t ↔ q = .ok (Pipe.apply ps x) ∧ t = s := by
  cases checked with
  | false => exact Pipe.Linked.run_iff (Pipe.linked ps) subject x s t q
  | true => exact Pipe.Linked.guarded_iff (Pipe.linked ps) subject x s t q

theorem fused (ps : List Package) (checked : Bool) (subject x : Flow.Val)
    (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (machine ps checked) (run ps subject x) s q t ↔
      Flow.Runs (Flow.system (Param.program (commands ps)))
        (Flow.call (Param.program (commands ps)) "run" [x] subject) s q t := by
  refine (run_iff ps checked subject x s t q).trans
    (Iff.trans ?_ (DefaultCall.call_iff (commands ps) [x] subject s t q).symm)
  rw [normal]
  rfl

def SameFlow (ps qs : List Package) :=
  ∀ checked subject x s q t, Flow.Runs (machine ps checked) (run ps subject x) s q t ↔
    Flow.Runs (machine qs checked) (run qs subject x) s q t

theorem flow_iff (ps qs : List Package) : SameFlow ps qs ↔ form ps = form qs := by
  rw [form_iff]
  constructor
  · intro h x
    let s := Flow.Module.initial (Pipe.functions 0 ps)
    have matchRuns := h false .undef x s (.ok (Pipe.apply ps x)) s
    rw [run_iff,run_iff] at matchRuns
    exact Except.ok.inj (matchRuns.mp ⟨rfl,rfl⟩).1
  · intro eq checked subject x s q t
    rw [run_iff,run_iff,eq]

theorem admissible_fusion (ps qs : List Package) :
    SameFlow ps qs ↔ Param.SameCall (Param.program (commands ps)) (Param.program (commands qs)) :=
  (flow_iff ps qs).trans (Param.flow_iff _ _).symm

theorem separate_runs (diff : form ps ≠ form qs) (checked : Bool)
    (subject : Flow.Val) (s : Flow.World) :
    ∃ a b, a ≠ b ∧
      Flow.Runs (machine ps checked) (run ps subject (probe ps qs)) s (.ok a) s ∧
      Flow.Runs (machine qs checked) (run qs subject (probe ps qs)) s (.ok b) s :=
  ⟨_,_,separates diff,(run_iff _ _ _ _ _ _ _).mpr ⟨rfl,rfl⟩,(run_iff _ _ _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.run_iff
#print axioms JsProof.JSCert.Source.Pipeline.fused
#print axioms JsProof.JSCert.Source.Pipeline.flow_iff
#print axioms JsProof.JSCert.Source.Pipeline.admissible_fusion
#print axioms JsProof.JSCert.Source.Pipeline.separate_runs
