import Test262ArrayPrototypeIndexRead
import Test262DescriptorProbe
import Test262PropertyHelper
import ObjectPlainReceiver

/-!
A named getter and setter close over the same array binding. They use
a non-index backing property. The propertyHelper writable trial reads
the indexed getter, writes through its setter, reads back the backing
field, and restores the original value through the same setter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayWritableProbe
open Values Objects
open ArrayLengthRestore (Memory)
open Arrays.Barrier (value)
open PlainReceiver (wrote wrote_iff)
open Assign (indexKey)
open DescriptorScripts (trial)
open JsProof.Test262.Properties (same same_iff)

structure Program where
  index : Nat
  inherited : Nat
  storage : Text
  stored : Nat
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Program.back (p : Program) := Key.string p.storage
def Program.key (p : Program) := indexKey p.index

def setter (p : Program) (v : Objects.Value) (h : Memory) : Outcome Unit Objects.Value :=
  match wrote ArraySize.inert h 1 p.back v 4 with
  | some t => (.normal (.primitive .undef),t)
  | none => (.typeError,h)

theorem setter_iff {p v h t} :
    setter p v h = (.normal (.primitive .undef),t) ↔
      Set ArraySize.inert h 1 p.back v (.object 1) 4 (.normal true,t) := by
  rw [← wrote_iff]
  unfold setter
  cases wrote ArraySize.inert h 1 p.back v 4 with
  | none => constructor <;> intro bad <;> cases bad
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

def call (p : Program) : Calls Unit
  | 7,_,[],h => (.normal (value p.inherited),h)
  | 8,_,[],h => (get ArraySize.inert h 1 p.back (.object 1) 4).getD (.typeError,h)
  | 9,_,[v],h => setter p v h
  | _,_,_,h => (.typeError,h)

def read (p : Program) (h : Memory) (k : Key) (v : Objects.Value) : Bool :=
  decide (get (call p) h 1 k (.object 1) 4 = some (.normal v,h))

def checkInitial (p : Program) (h : Memory) : Bool :=
  decide (call p 8 (.primitive .undef) [] h = (.normal (value p.stored),h)) &&
    read p h p.key (value p.stored)

def probe (p : Program) (h : Memory) : Option Memory := do
  guard (checkInitial p h)
  let o ← h.node 1
  guard ((o.own p.key).isSome)
  guard (read p h p.key (value p.stored))
  let proposed ← trial (value p.stored)
  guard (!same proposed (value p.stored))
  let t ← wrote (call p) h 1 p.key proposed 4
  guard (read p t p.back proposed)
  let z ← wrote (call p) t 1 p.key (value p.stored) 4
  guard (read p z p.back (value p.stored))
  return z

def Probed (p : Program) (h z : Memory) : Prop :=
  (∃ a b, call p 8 (.primitive .undef) [] h = (.normal a,h) ∧
    Get (call p) h 1 p.key (.object 1) 4 (.normal b,h) ∧ same b a = true) ∧
    Get (call p) h 1 p.key (.object 1) 4 (.normal (value p.stored),h) ∧
    (∃ o, h.node 1 = some o ∧ (o.own p.key).isSome = true) ∧
    (∃ proposed t, trial (value p.stored) = some proposed ∧ proposed ≠ value p.stored ∧
      Set (call p) h 1 p.key proposed (.object 1) 4 (.normal true,t) ∧
      Get (call p) t 1 p.back (.object 1) 4 (.normal proposed,t) ∧
      Set (call p) t 1 p.key (value p.stored) (.object 1) 4 (.normal true,z) ∧
      Get (call p) z 1 p.back (.object 1) 4 (.normal (value p.stored),z))

theorem probed {p h z} (ok : probe p h = some z) : Probed p h z := by
  obtain ⟨eq,step⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨o,hit,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨own,step⟩ := DescriptorScripts.guard_then.mp step
  obtain ⟨old,step⟩ := DescriptorScripts.guard_then.mp step
  obtain ⟨a,selected,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨ne,step⟩ := DescriptorScripts.guard_then.mp step
  obtain ⟨t,write,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨seen,step⟩ := DescriptorScripts.guard_then.mp step
  obtain ⟨u,undo,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨back,done⟩ := DescriptorScripts.guard_then.mp step
  cases done
  obtain ⟨initial,sameGet⟩ := Bool.and_eq_true_iff.mp eq
  refine ⟨⟨value p.stored,value p.stored,of_decide_eq_true initial,
    get_iff.mpr (of_decide_eq_true sameGet),(same_iff _ _).mpr rfl⟩,
    get_iff.mpr (of_decide_eq_true old),⟨o,hit,own⟩,
    a,t,selected,?_,wrote_iff.mp write,get_iff.mpr (of_decide_eq_true seen),
    wrote_iff.mp undo,get_iff.mpr (of_decide_eq_true back)⟩
  intro bad
  have sameValue := (same_iff _ _).mpr bad
  rw [sameValue] at ne
  cases ne

end JsProof.Test262.ArrayWritableProbe
