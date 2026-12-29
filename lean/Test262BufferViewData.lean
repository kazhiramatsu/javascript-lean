import ObjectBufferViewed
import Test262BufferSlotsDecode

/-!
DataView construction with explicit offset and count. When .buffer occurs the
ordinary prototype walk invokes the getter on the original receiver. Only isView
itself ignores its this argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferView
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Viewed


def key (v : String) := Key.string (BufferSlots.Read.ascii v)

def home (derived : Bool) : ObjectId := if derived then 3 else 1

def tag (derived : Bool) : ObjectId := if derived then 2 else 0

def dataSlot (offset length : Nat) : DataViews.Slot := ⟨5,offset,some length⟩

def dataSlots (offset count : Nat) : Viewed.Slots :=
  {data := fun i => if i = 6 then some (dataSlot offset count) else none}

/-- Object keys read during the default derived constructor and buffer
accessor lookup. The getter is on the intrinsic prototype only. -/
def realm (derived : Bool) : Heap Unit :=
  ⟨[{properties := [(key "prototype",.data (.object 1) false false false)]},
    {properties := [(key "buffer",.accessor (some 4) none false true)]},
    {prototype := some 0, properties := [(key "prototype",.data (.object 3) false false false)]},
    {prototype := some 1}, {}, {}, {prototype := some (home derived)}, {}, {}],()⟩

def readBuffer (slots : Viewed.Slots) : Calls Unit
  | 4,receiver,[],h => (viewBuffer slots receiver,h)
  | _,_,_,h => (.typeError,h)

def Inherits (d : Bool) : Prop :=
  ∀ call : Calls Unit, Get call (realm d) (tag d) (key "prototype") (.object (tag d)) 1
    (.normal (.object (home d)),realm d)

theorem inherits (d : Bool) : Inherits d := by
  intro call
  cases d <;> exact get_iff.mpr rfl

theorem data_access (d : Bool) (offset count : Nat) :
    Get (readBuffer (dataSlots offset count)) (realm d) 6 (key "buffer") (.object 6) 3
      (.normal (.object 5),realm d) := by
  cases d <;> exact get_iff.mpr rfl

structure Data where
  length : Nat
  offset : Nat
  count : Nat
  derived : Bool
  buffer : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Data.slots (d : Data) := dataSlots d.offset d.count
def Data.slot (d : Data) := dataSlot d.offset d.count

def Data.argument (d : Data) : Option Objects.Value :=
  if d.offset + d.count ≤ d.length then
    if d.buffer then
      match get (readBuffer d.slots) (realm d.derived) 6 (key "buffer") (.object 6) 3 with
      | some (.normal value,_) => some value
      | _ => none
    else some (.object 6)
  else none

theorem Data.ready (d : Data) (ok : d.offset + d.count ≤ d.length) :
    d.argument = some (.object (if d.buffer then 5 else 6)) := by
  rw [argument,ite_eq_left ok]
  split
  · unfold slots
    rw [get_iff.mp (data_access ..)]
  · rfl

theorem Data.argument_iff (d : Data) {arg} : d.argument = some arg ↔
    d.offset + d.count ≤ d.length ∧ arg = .object (if d.buffer then 5 else 6) := by
  constructor
  · intro yes
    by_cases valid : d.offset + d.count ≤ d.length
    · exact ⟨valid,Option.some.inj (yes.symm.trans (d.ready valid))⟩
    · rw [argument,ite_eq_right valid] at yes;cases yes
  · rintro ⟨yes,rfl⟩
    exact d.ready yes

theorem Data.created (d : Data) {arg} (made : d.argument = some arg) :
    Inherits d.derived ∧ d.slot.size 6 (.live d.length) = some d.count ∧
    d.slots.data 6 = some d.slot ∧
    (d.buffer = true → Get (readBuffer d.slots) (realm d.derived) 6 (key "buffer") (.object 6) 3
      (.normal arg,realm d.derived)) := by
  obtain ⟨valid,rfl⟩ := d.argument_iff.mp made
  refine ⟨inherits _,DataViews.fixed_size rfl valid,rfl,?_⟩
  intro yes
  rw [ite_eq_left yes]
  exact data_access ..

theorem Data.result (d : Data) {arg} (made : d.argument = some arg) (receiver : Objects.Value) :
    isView d.slots receiver [arg] = !d.buffer := by
  obtain ⟨_,rfl⟩ := d.argument_iff.mp made
  cases d.buffer <;> rfl

inductive Argument where
  | missing | primitive (x : Datum) | object | array | dataConstructor
  | backing (bytes : Nat)
  | sample (d : Data)
  deriving Repr, DecidableEq, Lean.ToExpr

def receiver (alias : Bool) : Objects.Value :=
  if alias then .undef else .object 7

def evaluate (alias : Bool) (arg : Argument) : Option Bool :=
  let noViews : Viewed.Slots := {}
  let check := isView noViews (receiver alias)
  match arg with
  | .missing => some (check [])
  | .primitive v => some (check [.primitive v])
  | .object | .array => some (check [.object 8])
  | .dataConstructor => some (check [.object 0])
  | .backing _ => some (check [.object 5])
  | .sample d => d.argument.map fun x => isView d.slots (receiver alias) [x]

theorem detached_call (arg : Argument) :
    evaluate false arg = evaluate true arg := rfl

end JsProof.Test262.BufferView
