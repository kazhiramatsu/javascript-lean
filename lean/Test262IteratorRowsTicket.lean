import Test262IteratorRows

/-! Checkpoint each arrow call over the shared methods array.
Keep the complete heap suffix and control registers after
each iteration. An equality is required for every proposed transition,
including the initial allocation and the empty pending list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRows
open Objects
open IteratorTrace (Memory data)
open IteratorGuest (loop)
open IteratorPlan (Apply)
open IteratorProxyBatch (Slot save restore)

abbrev State := List Apply × Memory
abbrev Trial := Apply → Memory → Option Memory

def step (f : Trial) : State → Option State
  | ([],h) => some ([],h)
  | (b::bs,h) => do return (bs,← f b h)

theorem step_back {f : Trial} {s t : State} {u : Memory}
    (ok : step f s = some t) (rest : loop f t.1 t.2 = some u) :
    loop f s.1 s.2 = some u := by
  obtain ⟨bs,h⟩ := s
  cases bs with
  | nil => cases ok; exact rest
  | cons b bs =>
    rw [step] at ok
    obtain ⟨a,ran,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    change loop f (b :: bs) h = some u
    rw [loop,ran]
    exact rest

structure Image where
  pending : List Apply
  nodes : List Object
  frames : List Slot
  sequences : List (ObjectId × List Values.Datum)
  deriving Lean.ToExpr

def image (s : State) : Image :=
  let regs := data s.2
  ⟨s.1,s.2.nodes.drop initial.nodes.length,regs.frames.map save,regs.sequences⟩

def Image.expand (i : Image) : State :=
  let regs := {data initial with frames := i.frames.map restore, sequences := i.sequences}
  (i.pending,⟨initial.nodes ++ i.nodes,{initial.extra with data := regs}⟩)

structure Ticket where
  start : Image
  one : Image
  two : Image
  three : Image
  four : Image
  five : Image
  deriving Lean.ToExpr

def propose (f : Trial) (s : State) : Option (Ticket × Memory) := do
  let t ← step f s
  let u ← step f t
  let v ← step f u
  let w ← step f v
  let z ← step f w
  guard z.1.isEmpty
  return (⟨image s,image t,image u,image v,image w,image z⟩,z.2)

theorem replay {f : Trial} {c : Ticket}
    (one : step f c.start.expand = some c.one.expand)
    (two : step f c.one.expand = some c.two.expand)
    (three : step f c.two.expand = some c.three.expand)
    (four : step f c.three.expand = some c.four.expand)
    (five : step f c.four.expand = some c.five.expand)
    (finished : c.five.pending = []) :
    loop f c.start.pending c.start.expand.2 = some c.five.expand.2 := by
  refine step_back one (step_back two (step_back three (step_back four (step_back five ?_))))
  change loop f c.five.pending c.five.expand.2 = some c.five.expand.2
  rw [finished]
  rfl

end JsProof.Test262.IteratorRows
