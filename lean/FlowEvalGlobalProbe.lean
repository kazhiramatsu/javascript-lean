import FlowEvalGlobalEvaluate
import Test262EvalGlobalProbe

/-!
Use the ordinary descriptor script for verifyProperty on the current
global heap. A configurable cell may disappear. The saved function
can still be invoked by reference after the helper finishes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalGlobalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store globals readGlobal
  readGlobal_eq)
variable {s t u w z : State} {caller strict direct : Bool} {x : String} {v : V}
open EvalGlobal (Scenario Claim Prior Attributes)
variable {p : Scenario} {program : EvalGlobal.Code} {claim : Claim}


open DescriptorScripts (Store)

def trial (x : String) (d : Descriptor) (fields : Attributes) (expected : Option V) :
    Code Store Unit :=
  closed (Descriptors.present globalId (key x) d (EvalGlobal.attributes fields expected) false)

theorem trial_eq (x : String) (d : Descriptor) (fields : Attributes) (expected : Option V)
    (h : Store) :
    effect (trial x d fields expected) h =
      (DescriptorScripts.verifyPresent h globalId (key x) d
        (EvalGlobal.attributes fields expected) false).map (Prod.mk ()) :=
  saved_eq h fun _ => (closed_iff (sys := Descriptors.isolated)).trans
    (Descriptors.present_matches ..)

def probe (x : String) (fields : Attributes) (expected : Option V) : Code State Unit :=
  .read fun s => fetch (s.globals.own (key x)) fun d =>
    (isolate (view s) (trial x d fields expected)).bind fun result =>
      (project result.2).bind fun _ => .read fun t =>
        require (t.globals.own (key x) = EvalGlobal.surviving d) (.done ())

theorem probe_eq (x : String) (fields : Attributes) (expected : Option V) (s : State) :
    store (probe x fields expected) s = EvalGlobal.probe s x fields expected := by
  rw [probe,store_read,EvalGlobal.probe]
  apply store_lookup
  intro d
  rw [store_bind,isolate_eq,trial_eq]
  cases DescriptorScripts.verifyPresent (view s) globalId (key x) d
      (EvalGlobal.attributes fields expected) false with
  | none => rfl
  | some h =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    apply store_after (project_eq ..)
    intro t
    rw [store_read,store_require];rfl

theorem probe_iff {fields expected} :
    Trace (probe x fields expected) s () t ↔
      ∃ d h, EvalGlobal.Probed s x fields expected t d h := by
  rw [Trace,store_trace,probe_eq,EvalGlobal.probe_iff]

def verify : Claim → Code State Unit
  | .binding value _ a => probe "x" a (some (EvalGlobal.scalar value))
  | .single _ a => probe "f" a none
  | .duplicate .. => .done ()

theorem verify_eq (claim : Claim) (s : State) :
    store (verify claim) s = EvalGlobal.verify s claim := by
  cases claim with
  | duplicate => rfl
  | _ => exact probe_eq ..

theorem verify_iff :
    Trace (verify claim) s () t ↔ EvalGlobal.Validated s claim t := by
  rw [Trace,store_trace,verify_eq,EvalGlobal.verify_iff]

theorem frame (h : Trace (verify claim) s () t) : t = {s with globals := t.globals} :=
  (verify_iff.mp h).frame

end JsProof.Test262.EvalGlobalComposition
