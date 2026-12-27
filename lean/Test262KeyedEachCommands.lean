import Test262KeyedEachObserve

/-!
Calls, buffer mutation and observations are interleaved with ordinary
keyed operations in one store. A saved callback is a closure over the
outer bindings, so later assignments are visible when it executes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

def makeReceiver (s : State) (x : String) : State :=
  let (v,t) := allocate s KeyedTable.object
  t.put x v

def run (strict : Bool) (s : State) : Command → Option State
  | .regular cmd => do return s.update (← KeyedTable.run s.store cmd)
  | .array b x vs => buffer s b x vs
  | .fromArray x => fromArray s x
  | .saveThis => some (s.put "globalObject" (.object global))
  | .receiver x => some (makeReceiver s x)
  | .callback fn => some {s with fn := some fn}
  | .counter x => some (s.setCount x 0)
  | .invoke c ch => do check (← invoke strict s c) ch
  | .pop b => do
    let (v,t) ← editArray s "results" .pop []
    t.assign b "result" v
  | .observe a e => observe s a e

def Step (strict : Bool) (s z : State) : Command → Prop
  | .regular cmd => ∃ t, KeyedTable.Step s.store t cmd ∧ z = s.update t
  | .array b x vs => buffer s b x vs = some z
  | .fromArray x => FromArray s x z
  | .saveThis => z = s.put "globalObject" (.object global)
  | .receiver x => z = makeReceiver s x
  | .callback fn => z = {s with fn := some fn}
  | .counter x => z = s.setCount x 0
  | .invoke c ch => ∃ r, Invoked strict s c r ∧ Checked r z ch
  | .pop b => ∃ v t, EditedArray s "results" .pop [] v t ∧ t.assign b "result" v = some z
  | .observe a e => Observed s a e z

theorem step_iff {strict : Bool} {s z : State} {cmd : Command} :
    run strict s cmd = some z ↔ Step strict s z cmd := by
  cases cmd with
  | regular cmd =>
    constructor
    · intro ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done;exact ⟨_,KeyedTable.step_iff.mp ran,rfl⟩
    · rintro ⟨_,ran,rfl⟩;exact repack (KeyedTable.step_iff.mpr ran) rfl
  | array _ _ _ => exact Iff.rfl
  | fromArray _ => exact fromArray_iff
  | invoke c ch =>
    constructor
    · intro ok
      obtain ⟨_,ran,test⟩ := unpack ok
      exact ⟨_,invoke_iff.mp ran,check_iff.mp test⟩
    · rintro ⟨_,ran,test⟩;exact repack (invoke_iff.mpr ran) (check_iff.mpr test)
  | pop b =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,pop,assigned⟩ := unpack ok
      exact ⟨_,_,editArray_iff.mp pop,assigned⟩
    · rintro ⟨_,_,pop,assigned⟩;exact repack (editArray_iff.mpr pop) assigned
  | observe _ _ => exact observe_iff
  | _ => constructor <;> intro ok <;> cases ok <;> rfl
end JsProof.Test262.KeyedEach
