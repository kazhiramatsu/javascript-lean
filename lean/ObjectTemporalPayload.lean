import ObjectTemporalDuration

/-!
Slot-bearing instances for the ISO 8601 calendar and UTC.
An ordinary object allocation clears any slot entry for the fresh id.
This is important even if the caller supplies data outside the heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal

inductive Payload where
  | instant (ns : Int)
  | date (d : Date)
  | time (t : Time)
  | dateTime (d : Date) (t : Time)
  | yearMonth (d : Date)
  | monthDay (d : Date)
  | zonedUTC (ns : Int)
  | duration (d : Duration)
  deriving Repr, Lean.ToExpr

def Payload.family : Payload → Family
  | .instant _ => .instant
  | .date _ => .date
  | .time _ => .time
  | .dateTime _ _ => .dateTime
  | .yearMonth _ => .yearMonth
  | .monthDay _ => .monthDay
  | .zonedUTC _ => .zonedDateTime
  | .duration _ => .duration

def Payload.valid : Payload → Bool
  | .instant n | .zonedUTC n => validInstant n
  | .date d | .monthDay d => d.date
  | .time t => t.valid
  | .dateTime d t => d.dateTime t
  | .yearMonth d => d.yearMonth
  | .duration d => d.valid

structure World (S : Type) where
  heap : Heap S
  internal : ObjectId → Option Payload
  symbol : SymbolId

namespace World
variable {S : Type}

def slots (w : World S) : Slots :=
  fun i f => match w.internal i with
    | some v => decide (v.family = f)
    | none => false

def push (w : World S) (o : Object) (payload : Option Payload) : World S where
  heap := (w.heap.allocate o).2
  internal j := if j = w.heap.nodes.length then payload else w.internal j
  symbol := w.symbol

def extendsHeap (w t : World S) : Prop :=
  t.heap.extra = w.heap.extra ∧ ∀ i o, w.heap.node i = some o →
    t.heap.node i = some o ∧ t.internal i = w.internal i

theorem unchanged (w : World S) : extendsHeap w w := ⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩

theorem append {x y z : World S} (xy : extendsHeap x y) (yz : extendsHeap y z) :
    extendsHeap x z := by
  refine ⟨yz.1.trans xy.1,?_⟩
  intro i o node
  obtain ⟨mid,b⟩ := xy.2 i o node
  obtain ⟨out,c⟩ := yz.2 i o mid
  exact ⟨out,c.trans b⟩

theorem push_preserves (w : World S) (o : Object) (v : Option Payload) :
    extendsHeap w (w.push o v) := by
  refine ⟨rfl,?_⟩
  intro i old node
  refine ⟨Heap.allocate_preserves node _,?_⟩
  change (if i = w.heap.nodes.length then v else w.internal i) = _
  rw [ite_eq_right (Nat.ne_of_lt (Heap.node_lt node))]

theorem push_state (w : World S) (o : Object) (v : Option Payload) :
    let i := w.heap.nodes.length
    w.heap.node i = none ∧ (w.push o v).heap.node i = some o ∧
    (w.push o v).internal i = v ∧ extendsHeap w (w.push o v) := by
  refine ⟨w.heap.allocate_fresh o,w.heap.node_allocate o,?_,push_preserves _ _ _⟩
  change (if w.heap.nodes.length = w.heap.nodes.length then v else _) = _
  rw [ite_eq_left rfl]

theorem unbranded (w : World S) (o : Object) (f : Family) :
    (w.push o none).slots w.heap.nodes.length f = false := by
  rw [slots,(push_state w o none).2.2.1]

def create (w : World S) (proto : Family → ObjectId) (v : Payload) :
    Option (ObjectId × World S) :=
  if v.valid then some (w.heap.nodes.length,w.push {prototype := some (proto v.family)} (some v))
  else none

def Created (w : World S) (proto : Family → ObjectId) (v : Payload) (i : ObjectId)
    (t : World S) : Prop :=
  v.valid = true ∧ w.heap.node i = none ∧
  t.heap.node i = some {prototype := some (proto v.family)} ∧
  t.internal i = some v ∧ t.slots i v.family = true ∧
  (∀ other, other ≠ v.family → t.slots i other = false) ∧ extendsHeap w t

theorem created (w : World S) (proto : Family → ObjectId) {v : Payload} (ok : v.valid = true) :
    ∃ i t, create w proto v = some (i,t) ∧ Created w proto v i t := by
  let o : Object := {prototype := some (proto v.family)}
  obtain ⟨fresh,node,slot,pres⟩ := push_state w o (some v)
  refine ⟨_,_,by rw [create,ok]; rfl,ok,fresh,node,slot,?_,?_,pres⟩
  · rw [slots,slot]
    change decide (v.family = v.family) = true
    exact decide_eq_true rfl
  · intro other ne
    rw [slots,slot]
    change decide (v.family = other) = false
    exact decide_eq_false (Ne.symm ne)

end World
end JsProof.Objects.Temporal
