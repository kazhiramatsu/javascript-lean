import FlowWithCaptureClosure
import Test262WithCaptureFrames

/-!
A closure made before entry retains the outer binding. A closure made
inside the block observes a subsequent update of its original receiver.
The pre-existing call frame distinguishes a formal, a local and a
captured variable from the object record.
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

open WithCapture (Placement activation)
open AnnexIteration (fire models)

def argument (loc : Placement) : Code State V :=
  inStore fun rs => returned rs (under (.object 1) (returning "x" loc.owner))

theorem argument_eq (loc v) :
    project (argument loc) (activation loc v) = WithCapture.nested loc v := by
  rw [project,argument,inStore_eq,
    returned_eq (under_eq (returning_eq "x" loc.owner) (.object 1)),WithCapture.nested]
  cases WithCapture.returned _ (activation loc v) <;> rfl

def early :=
  make [variableSlot "o" (.object 1),variableSlot "f" .undef,variableSlot "foo" .undef] []

def before (v : V) :=
  (normal (close "f" "foo" globalScope)).bind fun _ =>
  normal (under (.object 1) (write "foo" globalScope (constant v) true))

theorem before_eq (v) : store (before v) early = WithCapture.before v := by
  rw [before,store_then,normal_eq (close_eq _ _ _),WithCapture.before]
  exact continue_eq (normal_eq (under_eq (write_eq (constant_eq v) "foo" globalScope true)
    (.object 1)))

def late (v : V) :=
  make [variableSlot "o" (.object 1),variableSlot "f" .undef] [data "prop" v]

def mutate (i : ObjectId) (next : V) : Code State Unit := .read fun s =>
  (isolate s.heap (Flow.OrdinaryAccess.set (fire (ctx "prop").calls) i (key "prop")
    next (.object i) s.heap.nodes.length)).bind fun z =>
    match z.1 with
    | .normal true => .write ⟨s.chain,z.2⟩ (.done ())
    | _ => .blocked "failed property write"

theorem mutate_eq (i next s) : store (mutate i next) s = (do
    let (.normal true,t) ← Objects.set (ctx "prop").calls s.heap i (key "prop") next
      (.object i) s.heap.nodes.length | none
    pure (State.mk s.chain t)) := by
  rw [mutate,store_read,store_bind,isolate_eq,implementation_eq
    (Flow.OrdinaryAccess.set_iff (models _) ..)]
  cases Objects.set (ctx "prop").calls s.heap i (key "prop") next (.object i) s.heap.nodes.length with
  | none => rfl
  | some z => rcases z with ⟨(_|_)|_|_,t⟩ <;> rfl

def inside (next : V) :=
  (normal (under (.object 1) (write "f" globalScope (capture "f" "prop" environment)))).bind fun _ =>
    (load "o" globalScope).bind fun
    | .object i => mutate i next
    | _ => .blocked "unbound property receiver"

theorem inside_eq (old next) : store (inside next) (late old) = WithCapture.inside old next := by
  rw [inside,store_then,normal_eq (under_eq (write_eq (capture_eq _ _ _) _ _ _) _),
    WithCapture.inside]
  apply continue_eq;intro s
  rw [with_store (load_eq _ _)]
  apply continue_eq;rintro ⟨x,t⟩
  cases x with
  | object i =>
    dsimp only
    rw [mutate_eq];apply continue_eq;rintro ⟨out,u⟩
    rcases out with (_|_)|_|_ <;> rfl
  | _ => rfl

theorem later_value (old next) :
    ∃ t, Trace (inside next) (late old) () t ∧ t.chain = [globalScope] ∧ Trace (call "f") t next t := by
  obtain ⟨t,ran,chain,read⟩ := WithCapture.property_after old next
  refine ⟨t,store_trace.mpr ((inside_eq ..).trans ran),chain,?_⟩
  rw [Trace,trace_iff,call_eq _ _,read];rfl

end JsProof.Test262.WithCaptureComposition
