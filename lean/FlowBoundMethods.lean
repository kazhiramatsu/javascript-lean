import FlowObjectAccept
import ObjectBoundConstruct

/-! Bound function internal methods. The target executes as a request.
The forwarding and newTarget rules live in the caller. A rejected
construction never requests the target, including on the error path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.BoundMethods
open Objects.BoundForward (Call Build Binding redirected)
open Objects.ClassDefinition (Callable Constructible)
open ObjectEffect (Code lift)

structure Apply where
  target : Nat
  receiver : Objects.Value
  args : List Objects.Value

structure New where
  target : Nat
  args : List Objects.Value
  newTarget : Nat

variable {S : Type}

def dispatch (c : Call S) : Expansion (Objects.Heap S) Apply (Objects.Completion Objects.Value) :=
  fun q => lift fun h => c h q.target q.receiver q.args

def instantiate (f : Build S) : Expansion (Objects.Heap S) New (Objects.Completion Nat) :=
  fun q => lift fun h => f h q.target q.args q.newTarget

def invoke (b : Binding) (_receiver : Objects.Value) (args : List Objects.Value) :
    Code S Apply (Objects.Completion Objects.Value) Objects.Value :=
  .send ⟨b.target,b.receiver,b.args ++ args⟩

def send (b : Binding) (wrapper : Nat) (args : List Objects.Value) (newTarget : Nat) : New :=
  ⟨b.target,b.args ++ args,redirected wrapper b.target newTarget⟩

def construct (b : Binding) (wrapper : Nat) (kind : Callable) (args : List Objects.Value)
    (newTarget : Nat) : Code S New (Objects.Completion Nat) Nat :=
  if (Callable.bound kind).constructor then .send (send b wrapper args newTarget)
  else .done .typeError

variable {c : Call S} {f : Build S} {b : Binding} {r : Objects.Value} {xs : List Objects.Value}
  {i j n : Nat} {k : Callable} {h t : Objects.Heap S} {out : Objects.Completion Objects.Value} {answer : Objects.Completion Nat}

theorem call_iff :
    Runs (plain (dispatch c)) (invoke b r xs) h out t ↔ b.invoke c h r xs = some (out,t) := by
  rw [invoke,Runs.send_iff,and_iff_right (show (plain _).permit _ _ from trivial)]
  exact Runs.action_iff

theorem new_iff :
    Runs (plain (instantiate f)) (construct b i k xs n) h answer t ↔
      b.construct i k f h xs n = some (answer,t) := by
  rw [construct,Objects.BoundForward.Binding.construct]
  cases (Callable.bound k).constructor with
  | true =>
    rw [ite_eq_left rfl,Runs.send_iff,and_iff_right (show (plain _).permit _ _ from trivial)]
    exact Runs.action_iff
  | false =>
    change Runs (plain (instantiate f)) (.done (.typeError : Objects.Completion Nat)) h answer t ↔
      some (Objects.Completion.typeError,h) = some (answer,t)
    rw [Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem call_trace :
    VM.Trace (dispatch c) (VM.start (invoke b r xs) h) (VM.start (.done out) t) ↔
      b.invoke c h r xs = some (out,t) :=
  VM.execution_iff.trans call_iff

theorem new_trace :
    VM.Trace (instantiate f) (VM.start (construct b i k xs n) h)
        (VM.start (.done answer) t) ↔ b.construct i k f h xs n = some (answer,t) :=
  VM.execution_iff.trans new_iff

theorem returns_iff :
    Runs (plain (instantiate f)) (construct b i k xs n) h (.normal j) t ↔
      Constructible k ∧ f h b.target (b.args ++ xs) (redirected i b.target n) = some (.normal j,t) :=
  new_iff.trans Objects.BoundForward.returned_iff

theorem no_receiver (v : Objects.Value) :
    construct (S := S) {b with receiver := v} i k xs n = construct b i k xs n := rfl

theorem self_target (b : Binding) (i : Nat) (args : List Objects.Value) :
    send b i args i = ⟨b.target,b.args ++ args,b.target⟩ := by
  rw [send,redirected,ite_eq_left rfl]

theorem foreign_target (b : Binding) (args : List Objects.Value) (other : n ≠ i) :
    send b i args n = ⟨b.target,b.args ++ args,n⟩ := by
  rw [send,redirected,ite_eq_right other]

end JsProof.Flow.BoundMethods
