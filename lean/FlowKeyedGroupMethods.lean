import FlowKeyedGroupAcquire
import FlowClassToPrimitiveExotic

/-!
Next reads done before value and uses the saved method and iterator.
ToPropertyKey performs exotic and ordinary primitive conversion before
choosing symbol identity or string conversion.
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


def valueAfter (x : Exercise) (i : ObjectId) (done : V) : Operation (Option V) :=
  if Objects.Properties.truthy done then .done (.normal none)
  else Flow.ObjectEffect.next (KeyedConstruction.read (hooks x) i Keyed.Constructor.valueKey)
    fun v => .done (.normal (some v))

def stepValue (x : Exercise) : V → Operation (Option V)
  | .object i => Flow.ObjectEffect.next
      (KeyedConstruction.read (hooks x) i Keyed.Constructor.doneKey) (valueAfter x i)
  | _ => .done .typeError

theorem stepValue_eq (x : Exercise) (v : V) (h : Memory) :
    effect (stepValue x v) h = KeyedGroup.stepValue x v h := by
  cases v with
  | object i =>
    rw [stepValue,KeyedGroup.stepValue]
    apply chain (KeyedConstruction.read_eq ..)
    intro done t
    rw [valueAfter]
    split
    · rfl
    · rw [Flow.ObjectEffect.next,Flow.Linear.sequence,KeyedConstruction.read_eq]
      apply continue_eq
      rintro ⟨c,u⟩;cases c <;> rfl
  | _ => rfl

def next (x : Exercise) (it : ObjectId) : Operation (Option V) :=
  .read fun h => fetch h.extra.next fun method =>
    Flow.ObjectEffect.next (invoke x method (.object it)) (stepValue x)

theorem next_eq (x : Exercise) (it : ObjectId) (h : Memory) :
    effect (next x it) h = KeyedGroup.next x it h := by
  rw [next,effect,KeyedGroup.next]
  apply Flow.Linear.lookup_eq
  intro method
  exact chain (invoke_eq x method (.object it) h) (stepValue_eq x)

def coercion (x : Exercise) : Flow.Coercion.Methods Registers Empty Empty where
  get := KeyedConstruction.read (hooks x)
  callable := (conversion x).callable
  call fn self args := match fn with
    | .object i => KeyedConstruction.dispatch (hooks x) i self args
    | _ => .blocked "expected callable"

theorem coercion_models (x : Exercise) :
    Flow.Coercion.Models machine (coercion x) (conversion x) := by
  constructor
  · intro i k h c t
    rw [runs_iff]
    change effect (KeyedConstruction.read (hooks x) i k) h = some (c,t) ↔ _
    rw [KeyedConstruction.read_eq];rfl
  · intro _ _;rfl
  · intro fn self args h c t
    rw [runs_iff];cases fn <;> rfl

def asKey : V → Operation Key
  | .symbol i => .done (.normal (.symbol i))
  | v => fetch (ObjectBox.text v) fun s => .done (.normal (.string s))

theorem asKey_eq (v : V) (h : Memory) : effect (asKey v) h = toKey v h := by
  cases v with
  | symbol => rfl
  | _ => unfold asKey toKey;apply Flow.Linear.lookup_eq;intro s;rfl

def convert (x : Exercise) (v : V) : Operation Key :=
  Flow.ObjectEffect.next
    (Flow.Coercion.run (coercion x) Symbols.Constant.toPrimitive.id (some .string) v) asKey

theorem convert_eq (x : Exercise) (v : V) (h : Memory) :
    effect (convert x v) h = KeyedGroup.convert x v h := by
  rw [convert,KeyedGroup.convert]
  apply chain (implementation_eq (Flow.Coercion.run_iff (coercion_models x) ..) h)
  exact asKey_eq

def programs (x : Exercise) : KeyedGrouping.Actions Registers :=
  ⟨acquire x,next x,convert x⟩

theorem models (x : Exercise) : KeyedGrouping.Models (programs x) (methods x) :=
  ⟨acquire_eq x,next_eq x,convert_eq x⟩

end JsProof.Test262.KeyedGroupComposition
