import FlowAnnexPropertyPublish
import FlowLinearGuard
import Test262EvalGlobalAccess

/-!
Perform an ordinary Set on the projected heap with the actual global
receiver. Commit only a valid result with unchanged surrounding nodes.
Function publication chooses descriptor fields from the original
property and issues a separate Set after DefinePropertyOrThrow.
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


def project (h : DescriptorScripts.Store) : Code State Unit :=
  .read fun s => fetch (h.node globalId) fun g =>
    require (h.extra.invalid = false) <|
      let t := {s with globals := g}
      require (h.nodes = (view t).nodes) (.write t (.done ()))

theorem project_eq (s : State) (h : DescriptorScripts.Store) :
    store (project h) s = EvalGlobal.project s h := by
  rw [project,store_read,EvalGlobal.project]
  apply store_lookup
  intro g
  rw [store_require]
  apply continue_eq
  intro _
  rw [store_require]
  rfl

theorem project_iff {h} : Trace (project h) s () t ↔ EvalGlobal.Projection s h t := by
  rw [Trace,store_trace,project_eq,EvalGlobal.project_iff]

def assignment (x : String) (v : V) (fuel : Nat) :=
  Flow.OrdinaryAccess.set (AnnexIteration.fire DescriptorScripts.invoke)
    globalId (key x) v self fuel

theorem assignment_eq (x : String) (v : V) (fuel : Nat) (h : DescriptorScripts.Store) :
    effect (assignment x v fuel) h =
      Objects.set DescriptorScripts.invoke h globalId (key x) v self fuel :=
  implementation_eq (Flow.OrdinaryAccess.set_iff
    (AnnexIteration.models DescriptorScripts.invoke) ..) h

def write (x : String) (v : V) : Code State Unit :=
  .read fun s => (isolate (view s) (assignment x v (view s).nodes.length)).bind fun
    | (.normal true,h) => project h
    | _ => .blocked "failed assignment"

theorem write_eq (x : String) (v : V) (s : State) :
    store (write x v) s = EvalGlobal.write s x v := by
  rw [write,store_read,store_bind,isolate_eq,assignment_eq,EvalGlobal.write]
  dsimp only
  cases Objects.set DescriptorScripts.invoke (view s) globalId (key x) v self (view s).nodes.length with
  | none => rfl
  | some pair =>
    obtain ⟨result,h⟩ := pair
    cases result with
    | normal ok =>
      cases ok with
      | true => exact project_eq ..
      | false => rfl
    | _ => rfl

theorem write_iff : Trace (write x v) s () t ↔ EvalGlobal.Written s x v t := by
  rw [Trace,store_trace,write_eq,EvalGlobal.write_iff]

def define (x : String) (fields : Objects.Properties.Fields) : Code State Unit :=
  globals.lift id (update fun g => Objects.Properties.define g (key x) fields)

theorem define_eq (x : String) (fields : Objects.Properties.Fields) (s : State) :
    store (define x fields) s =
      (Objects.Properties.define s.globals (key x) fields).map fun g => {s with globals := g} := by
  rw [define,lift_store,update_eq]
  rfl

def publish (x : String) (v : V) : Code State Unit :=
  .read fun s => (define x (EvalGlobal.fields s.globals x v)).bind fun _ =>
    (write x v).bind fun _ => .read fun t =>
      require (t.globals.own (key x) = some (.data v true true (EvalGlobal.redefining s.globals x)))
        (.done ())

theorem publish_eq (x : String) (v : V) (s : State) :
    store (publish x v) s = EvalGlobal.publish x s v := by
  rw [publish,store_read,store_then,define_eq,EvalGlobal.publish]
  cases Objects.Properties.define s.globals (key x) (EvalGlobal.fields s.globals x v) with
  | none => rfl
  | some g =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    apply store_after (write_eq ..)
    intro t
    rw [store_read,store_require];rfl

theorem publish_iff : Trace (publish x v) s () t ↔ EvalGlobal.Published x s v t := by
  rw [Trace,store_trace,publish_eq,EvalGlobal.publish_iff]

end JsProof.Test262.EvalGlobalComposition
