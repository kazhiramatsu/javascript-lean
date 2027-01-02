import FlowKeyedGroupingLoop
import Test262KeyedGroup

/-!
Acquire @@iterator with the original object or string receiver.
Only normal calls on the obtained method reach capture. Save next
once in the returned heap, including effects from an accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


abbrev Operation (A : Type) := Code Memory (Objects.Completion A)

theorem chain {A B : Type} {op : Operation A} {k : A → Operation B}
    {get : Option (Outcome Registers A)} {next : A → Memory → Option (Outcome Registers B)}
    (first : effect op h = get) (thenDo : ∀ a t, effect (k a) t = next a t) :
    effect (Flow.ObjectEffect.next op k) h = (get >>= fun r => r.bind next) := by
  rw [Flow.ObjectEffect.next,Flow.Linear.sequence,first]
  apply continue_eq
  rintro ⟨c,t⟩
  cases c with
  | normal a => exact thenDo a t
  | _ => rfl

def invoke (x : Exercise) (method self : V) : Operation V :=
  match method with
  | .object fn => .read fun h =>
    if callable h fn then KeyedConstruction.dispatch (hooks x) fn self [] else .done .typeError
  | _ => .done .typeError

theorem invoke_eq (x : Exercise) (method self : V) (h : Memory) :
    effect (invoke x method self) h = some (KeyedGroup.invoke x h method self) := by
  cases method with
  | object fn => rw [invoke,effect,KeyedGroup.invoke];split <;> rfl
  | _ => rfl

def capture (x : Exercise) : V → Operation ObjectId
  | .object i => Flow.ObjectEffect.next (KeyedConstruction.read (hooks x) i Keyed.Constructor.nextKey)
      fun method => .read fun h =>
        .write {h with extra := {h.extra with next := some method}} (.done (.normal i))
  | _ => .done .typeError

theorem capture_eq (x : Exercise) (value : V) (h : Memory) :
    effect (capture x value) h = KeyedGroup.capture x value h := by
  cases value with
  | object i =>
    rw [capture,KeyedGroup.capture]
    apply chain (KeyedConstruction.read_eq ..)
    intro _ _;rfl
  | _ => rfl

def lookup (x : Exercise) (items : V) : Operation V :=
  match items with
  | .object i => KeyedConstruction.read (hooks x) i KeyedConstructor.iteratorKey
  | .primitive (.text _) => .read fun h =>
    Flow.OrdinaryAccess.get (KeyedConstruction.dispatch (hooks x)) ObjectBox.Brand.string.prototype
      KeyedConstructor.iteratorKey items h.nodes.length
  | _ => .blocked "unavailable iterator"

theorem lookup_eq (x : Exercise) (items : V) (h : Memory) :
    effect (lookup x items) h = KeyedGroup.lookup x items h := by
  cases items with
  | object => exact KeyedConstruction.read_eq ..
  | symbol => rfl
  | primitive d =>
    cases d with
    | text s =>
      rw [lookup,effect,KeyedGroup.lookup]
      exact implementation_eq (Flow.OrdinaryAccess.get_iff
        (KeyedConstruction.dispatches (hooks x)) ..) h
    | _ => rfl

def acquire (x : Exercise) (items : V) : Operation ObjectId :=
  Flow.ObjectEffect.next (lookup x items) fun fn =>
  Flow.ObjectEffect.next (invoke x fn items) (capture x)

theorem acquire_eq (x : Exercise) (items : V) (h : Memory) :
    effect (acquire x items) h = KeyedGroup.acquire x items h := by
  rw [acquire,KeyedGroup.acquire]
  apply chain (lookup_eq ..)
  intro fn t
  exact chain (invoke_eq x fn items t) (capture_eq x)

end JsProof.Test262.KeyedGroupComposition
