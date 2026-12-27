import ObjectLineageErrors
import ObjectToPrimitive

/-!
ECMA-262 (2025) §§7.3.3, 7.3.13, 7.3.20 and 20.1.3.5. GetV uses
ToObject for the lookup base and preserves the original receiver. Invoke
calls the returned method on that same receiver in the post-Get heap.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Invocation
open Values

structure Operations (S : Type) where
  realm : Boxing.Realm S
  get : Heap S → ObjectId → Key → Value → Option (Outcome S Value)
  callable : Heap S → ObjectId → Bool
  call : Heap S → ObjectId → Value → List Value → Option (Outcome S Value)

variable {S : Type}

def getV (ops : Operations S) (h : Heap S) (v : Value) (k : Key) :
    Option (Outcome S Value) := do
  let box ← Lineage.coerce ops.realm h v
  box.bind fun i t => ops.get t i k v

def apply (ops : Operations S) (h : Heap S) (v : Value) (args : List Value) :
    Value → Option (Outcome S Value)
  | .object id =>
    if ops.callable h id then ops.call h id v args else some (.typeError,h)
  | _ => some (.typeError,h)

def invoke (ops : Operations S) (h : Heap S) (v : Value) (k : Key) (args : List Value) :
    Option (Outcome S Value) := do
  let result ← getV ops h v k
  result.bind fun method t => apply ops t v args method

def locale (ops : Operations S) (h : Heap S) (v : Value) : Option (Outcome S Value) :=
  invoke ops h v Conversion.toStringKey []

inductive Retrieved (ops : Operations S) (h : Heap S) (v : Value) (k : Key) :
    Outcome S Value → Prop where
  | nullish : Lineage.Nullish v → Retrieved ops h v k (.typeError,h)
  | property : Lineage.coerce ops.realm h v = some (.normal i,t) →
      ops.get t i k v = some out → Retrieved ops h v k out

inductive Applied (ops : Operations S) (h : Heap S) (v : Value) (args : List Value) :
    Value → Outcome S Value → Prop where
  | invalid : (∀ i, method = .object i → ops.callable h i = false) →
      Applied ops h v args method (.typeError,h)
  | called : ops.callable h i = true → ops.call h i v args = some out →
      Applied ops h v args (.object i) out

inductive Invoked (ops : Operations S) (h : Heap S) (v : Value) (k : Key)
    (args : List Value) : Outcome S Value → Prop where
  | failed : Retrieved ops h v k (.typeError,t) → Invoked ops h v k args (.typeError,t)
  | thrown : Retrieved ops h v k (.throwValue e,t) → Invoked ops h v k args (.throwValue e,t)
  | method : Retrieved ops h v k (.normal fn,t) → Applied ops t v args fn out →
      Invoked ops h v k args out

variable {ops : Operations S} {h t : Heap S} {v fn : Value} {k : Key}
  {args : List Value} {out other : Outcome S Value}

theorem getV_iff : getV ops h v k = some out ↔ Retrieved ops h v k out := by
  constructor
  · intro ok
    rcases Lineage.coercion_cases ops.realm h v with ⟨nullish,bad⟩ | missing | ⟨i,s,box,_⟩
    · rw [getV,bad] at ok; cases ok; exact .nullish nullish
    · rw [getV,missing] at ok; cases ok
    · rw [getV,box] at ok; exact .property box ok
  · intro proof
    cases proof with
    | nullish bad => rcases bad with rfl | rfl <;> rfl
    | property boxed got => rw [getV,boxed]; exact got

theorem apply_iff : apply ops h v args fn = some out ↔ Applied ops h v args fn out := by
  constructor
  · intro ok
    cases fn with
    | primitive | symbol => cases ok; exact .invalid (fun _ bad => by cases bad)
    | object i =>
      rw [apply] at ok
      cases callable : ops.callable h i with
      | true => rw [callable] at ok; exact .called callable ok
      | false =>
        rw [callable] at ok; cases ok
        exact .invalid (fun j eq => by cases eq; exact callable)
  · intro proof
    cases proof with
    | invalid bad =>
      cases fn with
      | object i => rw [apply,bad i rfl]; rfl
      | _ => rfl
    | called yes call => rw [apply,yes]; exact call

theorem invoke_iff : invoke ops h v k args = some out ↔ Invoked ops h v k args out := by
  constructor
  · intro ok
    rw [invoke] at ok
    cases get : getV ops h v k with
    | none => rw [get] at ok; cases ok
    | some pair =>
      rw [get] at ok
      obtain ⟨r,s⟩ := pair
      cases r with
      | normal method => exact .method (getV_iff.mp get) (apply_iff.mp ok)
      | typeError => cases ok; exact .failed (getV_iff.mp get)
      | throwValue => cases ok; exact .thrown (getV_iff.mp get)
  · intro proof
    cases proof with
    | failed get | thrown get => rw [invoke,getV_iff.mpr get]; rfl
    | method get call => rw [invoke,getV_iff.mpr get]; exact apply_iff.mpr call

theorem Invoked.unique (first : Invoked ops h v k args out)
    (second : Invoked ops h v k args other) : out = other :=
  Option.some.inj ((invoke_iff.mpr first).symm.trans (invoke_iff.mpr second))

theorem nullish (bad : Lineage.Nullish v) :
    invoke ops h v k args = some (.typeError,h) :=
  invoke_iff.mpr (.failed (.nullish bad))

theorem non_callable (get : getV ops h v k = some (.normal fn,t))
    (bad : ∀ i, fn = .object i → ops.callable t i = false) :
    invoke ops h v k args = some (.typeError,t) :=
  invoke_iff.mpr (.method (getV_iff.mp get) (.invalid bad))

theorem success {result : Value} (ok : Invoked ops h v k args (.normal result,t)) :
    ∃ base boxed method next,
      Lineage.coerce ops.realm h v = some (.normal base,boxed) ∧
      ops.get boxed base k v = some (.normal (.object method),next) ∧
      ops.callable next method = true ∧ ops.call next method v args = some (.normal result,t) := by
  cases ok with
  | method got called =>
    cases got with
    | property boxed hit =>
      cases called with
      | called live call => exact ⟨_,_,_,_,boxed,hit,live,call⟩

end JsProof.Objects.Invocation
