import FlowEvalMetaBase
import FlowEvalTransfer
import Test262EvalMetaRun

/-!
JSCert's entering_eval_code and run_eval distinguish direct and
indirect execution. ES2025 §19.2.1.1 also consults the surrounding this
environment for new.target, super properties and super calls. Normal
super property evaluation reads the live home prototype and supplies the
original receiver. This restricted engine has no normal super call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalMetaComposition
open Flow.Linear
open GeneratorMeta (V key num str ascii)
open Values (Text)
open EvalScopes (Call)
open EvalMeta (Heap Frame Memory Body SiteInfo initial inner unexpected syntaxCtor targetId
  homeId methodId home mark save)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {h t u : Heap} {caller strict direct : Bool} {text name : Text} {v : V}
  {site : SiteInfo} {b : Body} {c : Call} {out : EvalResult.Completion}


open AnnexIteration (read read_eq)

def property (frame : Frame) (name : Text) : Code Heap EvalResult.Completion :=
  match frame with
  | .method i receiver =>
    .read fun h => fetch (h.node i) fun obj => fetch obj.prototype fun base =>
      (read unexpected base (.string name) receiver h.nodes.length).bind fun
      | .normal v => .done (.normal v)
      | _ => .blocked "abrupt super read"
  | _ => .blocked "missing home object"

theorem property_eq (frame : Frame) (name : Text) (h : Heap) :
    effect (property frame name) h = EvalMeta.property frame name h := by
  cases frame with
  | method i receiver =>
    rw [property,effect,EvalMeta.property]
    apply lookup_eq;intro obj
    cases obj.prototype with
    | none => rfl
    | some base =>
      dsimp only [fetch]
      rw [sequence,read_eq]
      apply continue_eq;rintro ⟨c,t⟩
      cases c <;> rfl
  | _ => rfl

theorem property_iff {frame} :
    Trace (property frame name) h out t ↔ EvalMeta.PropertyRead frame name h out t := by
  rw [Trace,trace_iff,property_eq,EvalMeta.property_iff]

def emit (site : SiteInfo) : EvalTransfer.Compiler Body Heap := fun direct _ b =>
  insist direct <|
    match b with
    | .target => fetch site.frame.newTarget fun v => .done (.normal v)
    | .property name => property site.frame name
    | .computed => (modify mark).bind fun _ => property site.frame (ascii "true")
    | .superCall _ => .blocked "super calls only tested for early errors"

theorem emit_eq (site : SiteInfo) (direct strict : Bool) (b : Body) (h : Heap) :
    effect (emit site direct strict b) h = EvalMeta.evaluate site direct strict b h := by
  unfold emit EvalMeta.evaluate
  rw [test]
  apply continue_eq;intro _
  cases b with
  | target =>
    cases site.frame.newTarget <;> rfl
  | property => exact property_eq ..
  | computed =>
    rw [resume,modify_eq]
    exact property_eq ..
  | superCall => rfl

theorem modeled (site : SiteInfo) (direct : Bool) :
    EvalTransfer.Models (EvalMeta.engine site direct) (emit site) := emit_eq site

theorem result_normal (run : Trace (emit site direct strict b) h out t) :
    ∃ v, out = .normal v := by
  rw [Trace,trace_iff,emit_eq] at run
  unfold EvalMeta.evaluate at run
  obtain ⟨_,_,hit⟩ := GeneratorMeta.unpack run
  cases b with
  | superCall => cases hit
  | target =>
    obtain ⟨v,_,done⟩ := GeneratorMeta.unpack hit
    cases done;exact ⟨_,rfl⟩
  | property | computed =>
    obtain ⟨_,_,_,_,v,_,_,_,eq,_⟩ := EvalMeta.property_iff.mp hit
    exact ⟨v,eq⟩

end JsProof.Test262.EvalMetaComposition
