import FlowBufferBuildConvert

/-!
Maximum length is read only when the options value is an object.
The subsequent prototype getter is a different lookup with its own
receiver. Each lookup is entered in the log before invoking a getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBuildComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferBuild
open DataViewFlow (Trace)
variable {r : Request} {h t : State} {host : Host} {v : Objects.Value} {err : Build.Error}
  {fresh : Fresh} {c : Case} {p xs ys : BufferBuild.Program}
  {strict : Bool} {receipt : Step Fresh} {results : List (Step Fresh)}


def readKey (r : Request) (event : Event) (id : ObjectId) (key : Key) (fuel : Nat) :
    Action Objects.Value :=
  .read fun h =>
    .write (mark h event)
      (takeReply (Flow.OrdinaryAccess.get (getterPlan r) id key (.object id) fuel))

theorem read_eq (r : Request) (event : Event) (id key fuel) (h : State) :
    effect (readKey r event id key fuel) h =
    (Objects.get (getter r) (mark h event) id key (.object id) fuel).map capture := by
  rw [readKey,effect,effect,reply_eq,implementation_eq
    (Flow.OrdinaryAccess.get_iff (getters r) id key (.object id) fuel)]

def optionSize (r : Request) : Objects.Value → Action (Option Nat)
  | .primitive .undef => .done (.ok none)
  | x => chain (quantity r x) fun n => .done (.ok (some n))

theorem option_eq (r : Request) (v : Objects.Value) (h : State) :
    effect (optionSize r v) h = Build.optional r v h := by
  cases v with
  | primitive d =>
    cases d with
    | undef => rfl
    | _ => exact chain_eq (quantity_eq ..) (fun _ _ => rfl)
  | _ => exact chain_eq (quantity_eq ..) (fun _ _ => rfl)

def maximum (r : Request) : Action (Option Nat) :=
  match r.options.value with
  | .object i => chain (readKey r .getMax i maxKey 3) (optionSize r)
  | _ => .done (.ok none)

theorem maximum_eq (r : Request) (h : State) :
    effect (maximum r) h = maxOption r h := by
  rw [maximum,maxOption]
  cases r.options.value with
  | object i => exact chain_eq (read_eq ..) (option_eq r)
  | _ => rfl

theorem checked {result : Except Build.Error (Option Nat)} :
    Trace (maximum r) h result t ↔ CheckedMax r h (result,t) := by
  rw [Trace,trace_iff,maximum_eq,max_iff]

def parent (r : Request) : Action ObjectId :=
  chain (readKey r .getPrototype 3 protoKey 2) fun v =>
    .done (.ok (match v with | .object i => i | _ => 4))

theorem parent_eq (r : Request) (h : State) :
    effect (parent r) h = prototype r h := by
  rw [parent,Build.prototype]
  exact chain_eq (read_eq ..) (fun _ _ => rfl)

theorem parent_iff {result : Except Build.Error ObjectId} :
    Trace (parent r) h result t ↔ Selected r h (result,t) := by
  rw [Trace,trace_iff,parent_eq,prototype_iff]

end JsProof.Test262.BufferBuildComposition
