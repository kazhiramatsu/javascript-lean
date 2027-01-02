import FlowTypedImmutableAccess
import Test262TypedImmutableAtomic
import JModelAtomicGate

/-!
Validate the view under the immutable-buffer proposal before delegating
to the atomic access machine. A blocked write leaves even an arbitrary,
possibly blocking, continuation and the supplied state untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableAtomicGate
open Test262 Test262.TypedImmutableAtomic
open Objects.TypedArrays (Slots Element)
open Objects.TypedArrays.Immutable (World)
open AtomicAccess (Location Request Fault)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

variable {S A : Type} {op : AtomicAccess.Op} {w : World} {slots : Slots} {x : Objects.Value}
  {s t : S} {request : Request S} {v : Except Fault A}

def receiver (answer : Flow.TypedLocks.Response) : AtomicAccess.Target :=
  match answer.completion with
  | some (.normal view) => ⟨some view,false⟩
  | _ => ⟨none,false⟩

def perform (op : AtomicAccess.Op) (slots : Slots) (w : World) (x : Objects.Value)
    (request : Request S) (resume : Location → Code S (Except Fault A)) :
    Code S (Except Fault A) :=
  let env : Flow.TypedLocks.Realm S := ⟨fun _ => slots,fun _ => w.load,fun _ => w.locked⟩
  (Flow.TypedLocks.inspect env (mode op) x).bind fun r =>
    AtomicGate.perform op (receiver r) request resume

theorem enter {resume : Location → Code S (Except Fault A)} :
    Ends (perform op slots w x request resume) s v t ↔
    Ends (AtomicGate.perform op (target (mode op) slots w x) request resume) s v t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,perform,Flow.Linear.sequence,Flow.TypedLocks.inspect_effect,
    AsyncMachine.relation,Flow.Linear.runs_iff]
  rfl

theorem blocked {e : Element} {n : Nat} (built : Ready e n w) (write : mode op = .write)
    (request : Request S) (resume : Location → Code S (Except Fault A)) (s : S) :
    Ends (perform op (TypedImmutableGate.slots e n) w (.object 3) request resume)
      s (.error .typeError) s := by
  apply enter.mpr
  apply AtomicGate.halts
  rw [write,target,Objects.TypedArrays.Immutable.write_locked
    (v := (TypedImmutableGate.full e n 1).view) (i := 3) rfl built.locked]
  rfl

def later (resume : Location → S → Except Fault A × S) (loc : Location) :
    Code S (Except Fault A) := .action (fun u => some (resume loc u)) "atomic continuation"

theorem invoke_iff {resume : Location → S → Except Fault A × S} :
    Ends (perform op slots w x request (later resume)) s v t ↔
      invoke op slots w x request resume s = (v,t) := by
  rw [enter,AsyncMachine.relation,Flow.Linear.runs_iff,AtomicGate.perform,Flow.Linear.sequence,
    AtomicGate.exact_effect,invoke,AtomicAccess.invoke]
  cases AtomicAccess.access op (target (mode op) slots w x) request s with
  | mk result after =>
    cases result with
    | error f => exact Option.some.injEq _ _ |>.to_iff
    | ok loc =>
      change effect (later resume loc) after = _ ↔ _
      rw [later,Flow.Linear.action,Option.some.injEq]

end JsProof.JSCert.Registered.ImmutableAtomicGate
