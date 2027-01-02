import FlowTryReceiverInvoke
import Test262TryReceiverCheck

/-!
Thread the heap across all three observation points, including the
scope restoration between the second and third probes. A replacement
can redirect the body even after the original function was thrown.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryReceiverComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V)
open TryCatchComposition (Statement Handler value value_eq value_iff property property_eq
  write write_eq localBlock local_eq accept accept_eq)
open TryReceiver (Write noBox text flag)
open Values (Text)
variable {s t : World} {p : Script} {w : Write} {v : V} {strict : Bool}

def beforeCall (p : Script) : Code World Unit :=
  match p.src with
  | .localName _ v _ _ => probe p.first.name "res1" v
  | _ => rebind p

def afterCall (p : Script) : Code World Unit :=
  match p.src with
  | .localName _ _ v _ => probe p.first.name "res2" v
  | _ =>
    (value false "global").bind fun global =>
      (property global p.first.name).bind fun field => write false "result" field

def finish (p : Script) : Code World Unit :=
  match p.src with
  | .localName _ _ _ v => probe p.first.name "res3" v
  | _ => .done ()

theorem before_eq (p : Script) (s) : store (beforeCall p) s = p.before s := by
  unfold beforeCall TryReceiver.Program.before
  cases p.src with
  | localName => exact probe_eq _ _ _ _
  | _ => exact rebind_eq _ _

theorem global_eq (s name) :
    store ((value false "global").bind fun global =>
      (property global name).bind fun field => write false "result" field) s =
    (do
      let global ← TryCatch.fetch false "global" s
      let v ← TryCatch.property s global name
      TryCatch.write false "result" v s) := by
  rw [store_bind,value_eq]
  cases TryCatch.fetch false "global" s with
  | none => rfl
  | some receiver =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_bind,property_eq]
    cases TryCatch.property s receiver name with
    | none => rfl
    | some field => exact write_eq _ _ field _

theorem after_eq (p : Script) (s) : store (afterCall p) s = p.after s := by
  unfold afterCall TryReceiver.Program.after
  cases p.src with
  | localName => exact probe_eq _ _ _ _
  | _ => exact global_eq _ _

theorem finish_eq (p : Script) (s) : store (finish p) s = p.finish s := by
  unfold finish TryReceiver.Program.finish
  cases p.src with
  | localName => exact probe_eq _ _ _ _
  | _ => rfl

def handler (p : Script) : Handler := fun v =>
  localBlock [("e",v)] <|
    (beforeCall p).bind fun _ =>
    (invoke p).bind fun _ =>
    (afterCall p).bind fun _ => .done (.normal none)

theorem handler_eq (p : Script) (v) : TryFlowComposition.Implements (handler p v) (p.handler v) := by
  unfold handler TryReceiver.Program.handler
  apply local_eq
  intro s
  dsimp only
  rw [resume,before_eq]
  apply continue_eq;intro a
  rw [resume,invoke_eq]
  apply continue_eq;intro t
  rw [resume,after_eq];rfl

def run (p : Script) := (accept (attempt p) (handler p)).bind fun _ => finish p

theorem run_eq (p : Script) : store (run p) p.initial = p.run := by
  rw [run,store_then,accept_eq (attempt_eq _) (handler_eq _),TryReceiver.Program.run]
  exact continue_eq (finish_eq p)

theorem run_iff : Trace (run p) p.initial () t ↔ TryReceiver.Executed p t := by
  rw [Trace,store_trace,run_eq,TryReceiver.run_iff]

end JsProof.Test262.TryReceiverComposition
