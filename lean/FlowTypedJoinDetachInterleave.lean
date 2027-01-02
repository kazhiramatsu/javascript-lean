import FlowTypedJoinDetachCast
import FlowLinearIsolate

/-! Install a real storage mutation between conversion and the first
indexed read. The selector for the delimiter has no dependency on
the indexed snapshot, which is formed from the post-mutation state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetachComposition
open TypedJoinDetach
open TypedJoinComposition (schedule models joined)
open TypedTransferPlans (methods methods_ok)
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text} {sep result : Text} {h t : Heap Nat}
open Flow.Linear (isolate isolate_eq sequence continue_eq)
open Flow.ObjectEffect (next continueWith)
open Flow.JoinSchedule (separator scan)
variable {A B : Type} {change : Code A B} {s u : A} {v' : B}

def interleave (sep : Text) (w : Witness) (before : Snapshot) (s : A)
    (change : Code A B) (observe : B → A → Snapshot) : Code (Heap Nat) (Objects.Completion Text) :=
  match w.length with
  | none => .done .typeError
  | some n => next (separator (hooks sep before) source) fun d =>
    (isolate s change).bind fun result =>
      scan (hooks sep (observe result.1 result.2)) ⟨w.id,n,d⟩ 0 [] n

theorem interleave_effect (ran : Trace change s v' u) (observe : B → A → Snapshot)
    (sep : Text) (w : Witness) (a : Snapshot) (h : Heap Nat) :
    effect (interleave sep w a s change observe) h =
      effect (execute sep w (observe v' u)) h := by
  rw [Trace,Flow.Linear.trace_iff] at ran
  unfold interleave execute Flow.TypedJoining.invoke
  cases w.length with
  | none => rfl
  | some n =>
    unfold Flow.ObjectEffect.next
    rw [sequence,sequence]
    apply continue_eq
    rintro ⟨out,t⟩
    cases out with
    | normal d =>
      dsimp only [continueWith]
      rw [sequence,isolate_eq,ran]
      rfl
    | _ => rfl

theorem interleave_iff (ran : Trace change s v' u) (observe : B → A → Snapshot) :
    Trace (interleave sep w a s change observe) h out t ↔
      Objects.TypedArrays.Join.Joined (ops sep (observe v' u)) w h source (out,t) := by
  rw [← execute_iff,Trace,Trace,Flow.Linear.trace_iff,Flow.Linear.trace_iff,
    interleave_effect ran]

end JsProof.Test262.TypedJoinDetachComposition
