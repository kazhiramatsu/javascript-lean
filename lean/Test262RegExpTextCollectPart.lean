import Test262RegExpTextCollectRead

/-! Divide one observation at the Array.from, map and concat boundaries.
The certificate proposes a suffix of new nodes for each operation and a
returned identity. Equality of the *whole* resulting heap is checked at
each cut. In particular, changes to old nodes or extra state cannot be
hidden by an incorrect checkpoint. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect.Cuts
open Objects
open StringScripts (World)

abbrev Pair := ObjectId × World

def drain (p : Program) (h : World) (r : Row) : Option Pair :=
  if r.extra.isSome then invoke p.body p.header h r else do
    let (x,t) ← RegExpBorrowedText.prepare p.header h r.literal
    if RegExpMatch.resolve t fromSites then
      let (a,u) ← RegExpTextClone.start x t p.header.input
      collect a u
    else none

def left (p : Program) (r : Row) (x : Pair) : Option Pair :=
  if r.extra.isSome then some x else project p.body.left (p.header.subject.length+2) x.1 x.2

def right (p : Program) (r : Row) (x y : Pair) : Option Pair :=
  if r.extra.isSome then some y else project p.body.right (p.header.subject.length+2) x.1 y.2

def merge (p : Program) (r : Row) (y z : Pair) : Option Pair :=
  if r.extra.isSome then some z else concat (2*(p.header.subject.length+2)) y.1 z.1 z.2

theorem uncut (a : drain p h r = some x) (b : left p r x = some y)
    (c : right p r x y = some z) (d : merge p r y z = some w) :
    invoke p.body p.header h r = some w := by
  cases he : r.extra with
  | some e =>
    rw [drain,ite_eq_left (show r.extra.isSome = true by rw [he];rfl)] at a
    rw [left,ite_eq_left (show r.extra.isSome = true by rw [he];rfl)] at b
    rw [right,ite_eq_left (show r.extra.isSome = true by rw [he];rfl)] at c
    rw [merge,ite_eq_left (show r.extra.isSome = true by rw [he];rfl)] at d
    cases b;cases c;cases d;exact a
  | none =>
    have off : ¬r.extra.isSome = true := by rw [he];decide
    rw [drain,ite_eq_right off] at a
    rw [left,ite_eq_right off] at b
    rw [right,ite_eq_right off] at c
    rw [merge,ite_eq_right off] at d
    rw [invoke,he]
    unfold evaluate
    obtain ⟨⟨rx,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp a
    dsimp only at rest
    split at rest
    next found =>
      obtain ⟨⟨it,u⟩,made,got⟩ := Assign.bind_some_iff.mp rest
      rw [ready]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left found,made]
      dsimp only
      rw [got]
      obtain ⟨i,v⟩ := x
      obtain ⟨j,s⟩ := y
      obtain ⟨k,q⟩ := z
      dsimp only at b c d ⊢
      rw [b];dsimp only;rw [c];exact d
    next => cases rest

structure Piece where
  id : ObjectId := 0
  nodes : List Objects.Object := []
  deriving Lean.ToExpr

def Piece.restore (x : Piece) (h : World) : Pair :=
  (x.id,{h with nodes := h.nodes ++ x.nodes})

def Piece.capture (h : World) (x : Pair) : Piece := ⟨x.1,x.2.nodes.drop h.nodes.length⟩

structure Delta where
  input : Piece := {}
  first : Piece := {}
  second : Piece := {}
  output : Piece := {}
  rest : Option (List Objects.Object) := some []
  deriving Lean.ToExpr

def Delta.x (d : Delta) (h : World) := d.input.restore h
def Delta.y (d : Delta) (h : World) := d.first.restore (d.x h).2
def Delta.z (d : Delta) (h : World) := d.second.restore (d.y h).2
def Delta.w (d : Delta) (h : World) := d.output.restore (d.z h).2

def Delta.last (d : Delta) (h : World) : Option World :=
  d.rest.map fun more => {h with nodes := (d.w h).2.nodes ++ more}

def capture (p : Program) (h : World) (r : Row) : Option (Delta × Option World) := do
  let x ← drain p h r
  let y ← left p r x
  let z ← right p r x y
  let w ← merge p r y z
  let last := inspect w.2 w.1 r.expected
  return (⟨.capture h x,.capture x.2 y,.capture y.2 z,.capture z.2 w,
    last.map fun u => u.nodes.drop w.2.nodes.length⟩,last)

end JsProof.Test262.RegExpTextCollect.Cuts
