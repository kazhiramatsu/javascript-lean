import FlowWithCaptureFrames
import Test262WithCaptureProgram

/-!
The VM retains the full final state. The existing observer projects
out the lexical chain and keeps the final heap. Effects of one
observation are inherited by the next one.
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

open WithCapture (objectState assigned changes openStart absent badObject)

def property (id : Nat) (name : String) : Code State V := inStore fun _ =>
  (WithEnvironment.get (ctx name).calls id (key name)).bind fun
  | .normal x => .done x
  | _ => .blocked "abrupt Get"

theorem property_eq (id name) :
    Models (property id name) (fun s => WithCapture.property id name s.heap) := by
  intro s
  dsimp only
  rw [property,inStore_eq,sequence,WithEnvironment.get_eq,WithCapture.property]
  apply congrArg
  apply continue_eq;rintro ⟨out,t⟩;cases out <;> rfl

def seed : WithCapture.Plan → State
  | .deletion old => objectState old
  | .before .. => early
  | .after old _ => late old
  | .argument loc v => WithCapture.activation loc v
  | .shadow old _ => assigned old
  | .primitive input old _ => make [variableSlot "o" input,variableSlot "foo" old] []
  | .invalid .. => absent
  | .abrupt before old .. => changes before old
  | .close old .. => closeStart old
  | .openAt outer field .. => openStart outer field

def single (x : Code State V) : Code State (List V) := x.bind fun v => .done [v]

theorem single_eq (x s) : project (single x) s =
    (project x s >>= fun r => some ([r.1],r.2)) := by
  rw [single,project,sequence,project];cases effect x s <;> rfl

def run : WithCapture.Plan → Code State (List V)
  | .deletion _ =>
    (normal reassign).bind fun _ =>
    (property 1 "test262id").bind fun a =>
    (load "test262id" globalScope).bind fun b => .done [a,b]
  | .before next => (before next).bind fun _ => single (call "f")
  | .after _ next => (inside next).bind fun _ => single (call "f")
  | .argument loc _ => single (argument loc)
  | .shadow _ next => (outside next).bind fun _ => .done [flag true]
  | .primitive input _ next =>
    (normal (under input (simple "foo" globalScope next))).bind fun _ =>
      single (load "foo" globalScope)
  | .invalid input next =>
    (normal (mustThrow badObject (under input (simple "x" globalScope next))
      (raise (.object 12)))).bind fun _ => .done []
  | .abrupt _ _ next payload skipped =>
    (normal (caught next payload skipped)).bind fun _ =>
    (load "a" globalScope).bind fun a =>
    (property 1 "a").bind fun b => .done [a,b]
  | .close _ next outer =>
    (closes next outer).bind fun _ =>
    (call "probeBody").bind fun a =>
    (load "x" globalScope).bind fun b => .done [a,b]
  | .openAt _ _ evaluated next =>
    (opens evaluated next).bind fun _ =>
    (call "probeBefore").bind fun a =>
    (call "probeExpr").bind fun b =>
    (call "probeBody").bind fun c => .done [a,b,c]

theorem run_eq (p) : project (run p) (seed p) = WithCapture.run p := by
  cases p <;> rw [run,seed,WithCapture.run]
  · rw [after,normal_eq reassign_eq]
    apply continue_eq;intro s
    rw [with_project (property_eq _ _)]
    apply continue_eq;rintro ⟨a,t⟩
    rw [with_project (load_eq _ _)];rfl
  · rw [after,before_eq]
    apply continue_eq;intro s
    rw [single_eq,projected (call_eq _)];rfl
  · rw [after,inside_eq]
    apply continue_eq;intro s
    rw [single_eq,projected (call_eq _)];rfl
  · rw [single_eq,argument_eq];rfl
  · rw [after,outside_eq];rfl
  · rw [after,normal_eq (under_eq (simple_eq _ _ _ _) _),WithCapture.boxed]
    apply continue_eq;intro s
    rw [single_eq,projected (load_eq _ _)];rfl
  · rw [after,normal_eq (mustThrow_eq (under_eq (simple_eq _ _ _ _) _) (raise_eq _) _)];rfl
  · rw [after,normal_eq (caught_eq _ _ _)]
    apply continue_eq;intro s
    rw [with_project (load_eq _ _)]
    apply continue_eq;rintro ⟨a,t⟩
    rw [with_project (property_eq _ _)];rfl
  · rw [after,closes_eq]
    apply continue_eq;intro s
    rw [with_project (call_eq _)]
    apply continue_eq;rintro ⟨a,t⟩
    rw [with_project (load_eq _ _)];rfl
  · rw [after,opens_eq]
    apply continue_eq;intro s
    rw [with_project (call_eq _)]
    apply continue_eq;rintro ⟨a,t⟩
    rw [with_project (call_eq _)]
    apply continue_eq;rintro ⟨b,u⟩
    rw [with_project (call_eq _)];rfl

theorem run_iff {p ys} :
    (∃ t, Trace (run p) (seed p) ys t ∧ t.heap = h) ↔ WithCapture.run p = some (ys,h) := by
  rw [← project_iff,run_eq]

end JsProof.Test262.WithCaptureComposition
