import Test262StringIndexHooksRealm
import ObjectTag

/-! Observe property reads and calls separately. The only use of a
boxed number is as a non-primitive result, so its number slot cannot
be accessed later. A fresh ordinary object has no overriding tag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringIndexHooks
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open DataViewPrimitive (Log ResultHeap Reply Exception noGetter read record raise)

def method : Option Field → Option Body
  | some (.method b) => some b
  | _ => none

def implementation (p : Hooks) : ObjectId → Option Body
  | 2 => method p.exotic
  | 3 => method p.numeric
  | 4 => method p.string
  | 5 => some .self
  | 6 => some .ordinary
  | 7 => some .poison
  | _ => none

def boxing : Boxing.Realm Log := ⟨1,fun _ => some 18,fun s _ _ => s⟩

def tags : Tagging.Operations Log where
  realm := boxing
  brands := {array := fun _ _ => false,proxy := fun _ _ => .ordinary}
  slots := fun _ _ => {}
  get := fun h i k _ => read h i k

def applyBody (h : ResultHeap) (r : Objects.Value) : Body → Option Reply
  | .give d => some (.normal (.primitive d),h)
  | .fresh =>
    let (id,t) := h.allocate plain
    some (.normal (.object id),t)
  | .box n => do
    let tr ← Boxing.run boxing h .call (.primitive (.number (.ofNat n)))
    return (tr.result.map Objects.Value.object,tr.heap)
  | .custom => some (raise h .custom)
  | .poison => some (raise h .harness)
  | .self => some (.normal r,h)
  | .ordinary => Tagging.run tags h r

theorem boxed (ok : applyBody h r (.box n) = some out) :
    ∃ tr, Boxing.Executes boxing h .call (.primitive (.number (.ofNat n))) tr ∧
      (tr.result.map Objects.Value.object,tr.heap) = out := by
  rw [applyBody] at ok
  obtain ⟨_,ran,eq⟩ := Assign.bind_some_iff.mp ok
  exact ⟨_,Boxing.run_iff.mp ran,Option.some.inj eq⟩

theorem inherited (ok : applyBody h r .ordinary = some out) :
    Tagging.Describes tags h r out := Tagging.sound ok

def call (p : Hooks) (h : ResultHeap) (v r : Objects.Value) (args : List Objects.Value) := do
  let .object i := v | none
  let b ← implementation p i
  applyBody (record h (.invoke i r args)) r b

def callable (p : Hooks) (_ : ResultHeap) : Objects.Value → Bool
  | .object i => (implementation p i).isSome
  | _ => false

def ops (p : Hooks) : Strings.Ops Log where
  codec := StringScripts.codec
  conversion := ⟨read,callable p,call p⟩
  toPrimitive := symbol
  isRegExp := fun _ _ => none

theorem invoked (ok : (ops p).conversion.call h f r args = some out) :
    ∃ i b, f = .object i ∧ implementation p i = some b ∧
      applyBody (record h (.invoke i r args)) r b = some out := by
  cases f with
  | object i =>
    change call p h (.object i) r args = _ at ok
    unfold call at ok
    obtain ⟨b,impl,ran⟩ := Assign.bind_some_iff.mp ok
    exact ⟨_,_,rfl,impl,ran⟩
  | _ => cases ok

end JsProof.Test262.StringIndexHooks
