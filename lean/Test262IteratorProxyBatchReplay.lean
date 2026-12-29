import Test262IteratorProxyBatchCut

/-! Group the kernel work by loop iteration. Each checkpoint includes
the complete suffix of the initial realm and the pending iterator
records, including suspended flatMap inner iterators. Nothing from
the elaborator is trusted to establish a state transition. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyBatch
open Objects
open GeneratorMeta (V)
open IteratorTrace (Frame Memory data)
open IteratorProxyField (Stamp stamp)
open Iteration.Helper (Phase)

abbrev Slot := Stamp × Option (ObjectId × V)

def save (f : ObjectId × Frame) : Slot :=
  match f.2.phase with
  | .suspendedYield (some r) => (stamp f,some (r.iterator,r.method))
  | _ => (stamp f,none)

def restore (s : Slot) : ObjectId × Frame :=
  let (i,f) := s.1.expand
  match s.2 with
  | some (j,m) => (i,{f with phase := .suspendedYield (some ⟨j,m⟩)})
  | none => (i,f)

theorem slot_roundtrip (f : ObjectId × Frame) : restore (save f) = f := by
  obtain ⟨i,⟨r,cursor,phase⟩⟩ := f
  cases phase with
  | suspendedYield inner => cases inner <;> rfl
  | _ => rfl

structure Image where
  cls : Nat
  pending : List Pair
  nodes : List Object
  frames : List Slot
  sequences : List (ObjectId × List Values.Datum)
  deriving Lean.ToExpr

def image (s : State) : Image :=
  let regs := data s.2.2
  ⟨s.1,s.2.1,s.2.2.nodes.drop IteratorInputs.start.nodes.length,regs.frames.map save,
    regs.sequences⟩

def Image.expand (i : Image) : State :=
  let base := IteratorInputs.start
  let regs := {data base with frames := i.frames.map restore, sequences := i.sequences}
  (i.cls,i.pending,⟨base.nodes ++ i.nodes,{base.extra with data := regs}⟩)

abbrev Hold := Nat × Nat × Nat × Nat × Nat

structure Midpoint where
  cursor : Option Hold
  state : Image
  deriving Lean.ToExpr

def point (m : Mid) : Midpoint :=
  let recd := m.1.map fun (g,i,k) => (g.relay.log,g.target,g.proxy,i,k)
  ⟨recd,image m.2⟩

def Midpoint.expand (m : Midpoint) : Mid :=
  let cursor := m.cursor.map fun (log,target,px,i,k) =>
    (IteratorProxyMap.graph log target px,i,k)
  (cursor,m.state.expand)

structure Ticket where
  start : Image
  a : Midpoint
  one : Image
  b : Midpoint
  two : Image
  c : Midpoint
  three : Image
  d : Midpoint
  four : Image
  e : Midpoint
  five : Image
  deriving Lean.ToExpr

def propose (p : Program) : Option Ticket := do
  let s ← prepare p
  let a ← pause p s
  let t ← finish p a
  let b ← pause p t
  let u ← finish p b
  let c ← pause p u
  let v ← finish p c
  let d ← pause p v
  let w ← finish p d
  let e ← pause p w
  let z ← finish p e
  return ⟨image s,point a,image t,point b,image u,point c,image v,point d,image w,point e,image z⟩

theorem replay {p : Program} {c : Ticket}
    (first : prepare p = some c.start.expand)
    (one : step p c.start.expand = some c.one.expand)
    (two : step p c.one.expand = some c.two.expand)
    (three : step p c.two.expand = some c.three.expand)
    (four : step p c.three.expand = some c.four.expand)
    (five : step p c.four.expand = some c.five.expand)
    (finished : c.five.pending = []) : check p = true := by
  rw [check,first]
  change loop p 5 c.start.expand = true
  rw [loop,one]
  change loop p 4 c.one.expand = true
  rw [loop,two]
  change loop p 3 c.two.expand = true
  rw [loop,three]
  change loop p 2 c.three.expand = true
  rw [loop,four]
  change loop p 1 c.four.expand = true
  rw [loop,five]
  change c.five.pending.isEmpty = true
  rw [finished]
  rfl

end JsProof.Test262.IteratorProxyBatch
