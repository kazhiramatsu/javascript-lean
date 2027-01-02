import FlowWithCaptureMachine
import FlowClassCopyMethods

/-!
Boxing precedes installation of the object record. The body receives
the updated heap. All completions restore the saved chain, including
a thrown completion and returns from a nested function.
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

open Flow.PropertyTransfer (compile assignment compiled assignment_iff pack)
open WithCapture (operations badObject)

def box (v : V) :=
  compile (assignment (AnnexIteration.fire (ctx "x").calls) operations.box)
    (Objects.Assign.toObject v)

theorem box_eq (v h) : effect (box v) h =
    ((Objects.Assign.toObject v).run operations h).map pack :=
  compiled (assignment_iff (AnnexIteration.models _) _) _ _

def extend (chain : Chain) (r : Objects.Completion Nat) (body : Block) : Block :=
  match r with
  | .typeError => .done (.thrown badObject)
  | .throwValue e => .done (.thrown e)
  | .normal i => .read fun s =>
      .write ⟨.object i true :: chain,s.heap⟩ <|
        body.bind fun out => .read fun t =>
          .write ⟨chain,t.heap⟩ (.done (out.fill .undef))

def under (v : V) (body : Block) : Block := .read fun s =>
  (inStore fun _ => box v).bind fun r => extend s.chain r.1 body

theorem under_eq {body : Block} (law : ∀ s, effect body s = op s) (v s) :
    effect (under v body) s = WithCapture.under v op s := by
  rw [under,effect,sequence,inStore_eq,box_eq,WithCapture.under]
  cases (Objects.Assign.toObject v).run operations s.heap with
  | none => rfl
  | some t =>
    obtain ⟨status,h,events⟩ := t
    cases status with
    | normal id =>
      dsimp only [Option.map,saved,pack,Bind.bind,Option.bind,extend]
      rw [effect,effect,sequence,law]
      apply continue_eq;rintro ⟨out,t⟩;rfl
    | _ => rfl

theorem restored {body : Block} {out} (ran : Trace (under v body) s out t) :
    t.chain = s.chain := by
  rw [Trace,trace_iff,under_eq (body := body) (op := effect body) (fun _ => rfl)] at ran
  exact WithCapture.restored ran

theorem entered {body : Block} {i out} :
    Trace (under (.object i) body) s out t ↔
      ∃ z u, Trace body ⟨.object i true :: s.chain,s.heap⟩ z u ∧
        out = z.fill .undef ∧ t = ⟨s.chain,u.heap⟩ := by
  rw [Trace,trace_iff,under_eq (body := body) (op := effect body) (fun _ => rfl)]
  constructor
  · intro ok
    change (do
      let (z,u) ← effect body ⟨.object i true :: s.chain,s.heap⟩
      pure (z.fill .undef,State.mk s.chain u.heap)) = some (out,t) at ok
    obtain ⟨⟨z,u⟩,work,res⟩ := GeneratorMeta.unpack ok
    cases res; exact ⟨z,u,trace_iff.mpr work,rfl,rfl⟩
  · rintro ⟨z,u,work,rfl,rfl⟩
    exact WithCapture.under_object (trace_iff.mp work)

end JsProof.Test262.WithCaptureComposition
