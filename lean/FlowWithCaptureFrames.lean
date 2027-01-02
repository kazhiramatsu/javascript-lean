import FlowWithCapturePlacement
import FlowWithCaptureExit

/-!
The comma expression and direct eval finish before entering the
with record. The three closures created before evaluation, in the
expression, and in the body can all be called in the final store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open WithCapture (Memory Store State Chain Record Action ctx make data variableSlot)
open GeneratorMeta (V key num flag)
open WithEval (globalScope environment)
open ReturnFlowComposition (follow follow_eq invoke invoke_eq)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

open WithCapture (openStart)

def nestedAssignment : Right := fun rs =>
  WithEvalComposition.assign (ctx "probeBody") rs globalScope
    (capture "probeBody" "x" environment rs)

theorem nested_eq : Side nestedAssignment WithCapture.nestedAssignment :=
  fun rs h => WithEvalComposition.assign_eq (capture_eq "probeBody" "x" environment rs)
    (ctx "probeBody") rs globalScope h

def body (next : V) :=
  under (.object 1) (follow (simple "x" environment next true)
    (write "_" globalScope nestedAssignment true))

theorem body_eq (next s) : effect (body next) s = WithCapture.body next s :=
  under_eq (follow_eq (simple_eq "x" environment next true)
    (write_eq nested_eq "_" globalScope true)) (.object 1) s

def closeStart (old : V) := make [variableSlot "probeBody" .undef,variableSlot "x" .undef,
    variableSlot "_" .undef] [data "x" old]

def closes (next outer : V) :=
  (normal (body next)).bind fun _ => normal (simple "x" globalScope outer true)

theorem closes_eq (old next outer) :
    store (closes next outer) (closeStart old) = WithCapture.closes old next outer := by
  rw [closes,store_then,normal_eq (body_eq _),WithCapture.closes]
  exact continue_eq (normal_eq (simple_eq "x" globalScope outer true))

def opens (evaluated next : V) : Code State Unit :=
  (normal (close "probeBefore" "x" globalScope)).bind fun _ =>
  require (ScopeEval.instantiate false [[]] "x" = .caller) <|
    (normal (simple "x" globalScope evaluated true)).bind fun _ =>
    (normal (close "probeExpr" "x" globalScope)).bind fun _ =>
    (load "objectRecord" globalScope).bind fun
    | .object 1 => normal (body next)
    | _ => .blocked "unexpected with object"

theorem opens_eq (outer field evaluated next) :
    store (opens evaluated next) (openStart outer field) =
    WithCapture.opens outer field evaluated next := by
  rw [opens,store_then,normal_eq (close_eq _ _ _),WithCapture.opens]
  apply continue_eq; intro s
  rw [store_require]
  apply continue_eq; intro
  rw [store_then,normal_eq (simple_eq _ _ _ _)]
  apply continue_eq; intro t
  rw [store_then,normal_eq (close_eq _ _ _)]
  apply continue_eq;intro u
  rw [with_store (load_eq _ _)]
  apply continue_eq;rintro ⟨x,h⟩
  cases x with
  | object i => match i with
    | 0 | _+2 => rfl
    | 1 => exact normal_eq (body_eq _) _
  | _ => rfl

theorem three (outer field evaluated next) :
    ∃ t, Trace (opens evaluated next) (openStart outer field) () t ∧
      t.chain = [globalScope] ∧ Trace (call "probeBefore") t evaluated t ∧
      Trace (call "probeExpr") t evaluated t ∧ Trace (call "probeBody") t next t ∧
      WithCapture.load "_" globalScope t = WithCapture.load "probeBody" globalScope t := by
  obtain ⟨t,run,chain,a,b,c,same⟩ := WithCapture.opened outer field evaluated next
  refine ⟨t,store_trace.mpr ((opens_eq ..).trans run),chain,?_,?_,?_,same⟩
  · rw [Trace,trace_iff,call_eq _ _,a];rfl
  · rw [Trace,trace_iff,call_eq _ _,b];rfl
  · rw [Trace,trace_iff,call_eq _ _,c];rfl

end JsProof.Test262.WithCaptureComposition
