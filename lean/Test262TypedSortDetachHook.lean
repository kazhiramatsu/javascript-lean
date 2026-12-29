import ObjectBufferLockTransfer
import ObjectExoticPrimitive
import Test262SymbolIdentity
import Test262TypedSortCallsFrame

/-!
The fresh return object does not escape ToNumber. Indices 0 and 1 are
local to each invocation. Both the backing block and the flag are
carried through the actual @@toPrimitive GetMethod and Call.
DetachArrayBuffer (ECMA-262 2025 §25.1.3.5) is idempotent on these
mutable ArrayBuffers with an undefined detach key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Buffers.Lock (Buffer detach detached_again)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)

structure State where
  data : Buffer
  called : Bool

def primitiveId := Symbols.Constant.toPrimitive.id
def frame (s : State) : Heap State :=
  ⟨[{properties:=[(.symbol primitiveId,.fresh (.object 1))]},{}],s⟩

def operations : Conversion.Operations State where
  get h i k := Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 1
  callable _ f := decide (f = .object 1)
  call h fn self args := do
    guard (fn = .object 1 ∧ self = .object 0 ∧ args = [str "number"])
    return (.normal .undef,{h with extra := {h.extra with called := true}})

def exotic (s : State) :=
  Conversion.Exotic.run operations primitiveId (frame s) (some .number) (.object 0)

theorem coercion (s : State) :
    Conversion.Exotic.FromObject operations primitiveId (frame s) 0 (some .number)
      (.normal .undef,frame {s with called := true}) :=
  Conversion.Exotic.fromObject_iff.mp rfl

def invoke (s : State) (q : Query) : Option (Number × State) := do
  let ⟨.primitive .undef,[_,_]⟩ := issue q | none
  let b ← detach s.data
  let (.normal (.primitive v),h) ← exotic ⟨b,s.called⟩ | none
  let k ← ArrayScripts.primitiveNumber v
  return (if k.isNaN then .ofNat 0 else k,h.extra)

structure Compared (s : State) (q : Query) (t : State) : Prop where
  call : issue q = ⟨.undef,[q.1,q.2]⟩
  detached : detach s.data = some t.data
  converted : Conversion.Exotic.FromObject operations primitiveId
    (frame ⟨t.data,s.called⟩) 0 (some .number) (.normal .undef,frame t)
  number : ArrayScripts.primitiveNumber .undef = some .nan
  result : invoke s q = some (.ofNat 0,t)
  writesFlag : t.called = true

theorem compared {b t : Buffer} (cut : detach b = some t) (flag : Bool) (q : Query) :
    Compared ⟨b,flag⟩ q ⟨t,true⟩ := by
  refine ⟨rfl,cut,coercion _,rfl,?_,rfl⟩
  change (detach b).bind _ = _
  rw [cut]
  rfl

inductive Schedule : State → List Query → State → Prop where
  | endAt : Schedule s [] s
  | next : Compared s q t → Schedule t qs u → Schedule s (q::qs) u

theorem later {b t : Buffer} (cut : detach b = some t) (qs : List Query) :
    Schedule ⟨t,true⟩ qs ⟨t,true⟩ := by
  induction qs with
  | nil => exact .endAt
  | cons q qs ih => exact .next (compared (detached_again cut) true q) ih

theorem effects {b t : Buffer} (cut : detach b = some t) {qs : List Query} (seen : qs ≠ []) :
    Schedule ⟨b,false⟩ qs ⟨t,true⟩ := by
  cases qs with
  | nil => exact False.elim (seen rfl)
  | cons q qs => exact .next (compared cut false q) (later cut qs)

theorem silent {s : State} (never : Schedule ⟨b,false⟩ [] s) : s.called = false := by
  cases never
  rfl
end JsProof.Test262.TypedSortDetach
