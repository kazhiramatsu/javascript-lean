import Test262RegExpNumberSplitClip

/-! Compact witnesses start at the freshly allocated sticky
splitter. Replay checks the whole state at every cut, including
all older objects, the original regexp and the receiver prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNumberSplit
open Objects
open StringScripts (State)
open RegExpSplit.Entry (Check)
open PostTest.Piece (chunk)

structure Mark where
  prev : Nat
  index : Nat
  count : Nat
  fuel : Nat
  stop : Option (Objects.Completion Objects.Value)
  nodes : List Objects.Object
  deriving Lean.ToExpr

def mark (x : Session) (f : Check State) : Mark :=
  let y := f.state.1
  ⟨y.prev,y.index,y.count,f.fuel,f.stop,f.state.2.nodes.drop x.input.q.splitter⟩

def restore (x : Session) (m : Mark) : Check State :=
  let h := x.input.heap
  let t := {h with nodes := h.nodes.take x.input.q.splitter ++ m.nodes}
  ⟨(⟨m.prev,m.index,m.count⟩,t),m.fuel,m.stop⟩

def width := 4

def trace (x : Session) : Nat → Check State → Option (List Mark)
  | 0,_ => some []
  | n+1,f => do
    let g ← chunk x.step width f
    return mark x g :: (← trace x n g)

def propose (a : Program) (c : Checkpoint) (blocks : Nat) : Option (List Mark) := do
  let x ← setup a c
  trace x blocks x.first

def atMark (x : Session) (ms : List Mark) : Nat → Check State
  | 0 => x.first
  | k+1 => restore x ((ms.drop k).headD ⟨0,0,0,0,none,[]⟩)

def before (a : Program) (c : Checkpoint) (ms : List Mark) (k : Nat) :=
  (setup a c).map fun x => atMark x ms k

def advance (a : Program) (c : Checkpoint) (ms : List Mark) (k : Nat) := do
  let x ← setup a c
  chunk x.step width (atMark x ms k)

def remaining (a : Program) (c : Checkpoint) (ms : List Mark) (k : Nat) := do
  let x ← setup a c
  x.endAt a (atMark x ms k)

theorem previous (hit : advance a c ms k = before a c ms (k+1))
    (later : remaining a c ms (k+1) = some true) : remaining a c ms k = some true := by
  unfold remaining at *
  unfold advance before at hit
  cases found : setup a c with
  | none => rw [found] at later;cases later
  | some x =>
    rw [found] at hit later
    exact (resumed (x := x) (f := atMark x ms k) (g := atMark x ms (k+1))
      (k := width) hit a).trans later

theorem complete (first : format a = some c) (all : remaining a c ms 0 = some true) :
    check a = true := by
  obtain ⟨x,ok,done⟩ := Assign.bind_some_iff.mp all
  exact stages first ((linked ok).trans done)

end JsProof.Test262.RegExpNumberSplit
