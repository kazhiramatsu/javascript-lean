import Test262StringPatternParts

/-! Replay a block against independently checked world snapshots.
The untrusted suggestion only records the suffix after the initial
intrinsic objects. Equality in each Part checks the WHOLE resulting
heap, including all pre-existing nodes and the auxiliary state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPatternValues.Parts
open StringScripts (World)
open Objects

structure Mark where
  task : Task
  nodes : List Object
  deriving Lean.ToExpr

def save (base : World) (x : Task) (h : World) : Mark :=
  ⟨x,h.nodes.drop base.nodes.length⟩

def restore (base : World) (m : Mark) : World :=
  {base with nodes := base.nodes ++ m.nodes}

def propose (base : World) (f : Frame) : Nat → Task → World → Option (List Mark)
  | 0,.sequence [],h => some [save base (.sequence []) h]
  | 0,_,_ => none
  | n+1,x,h => do
    let (y,t) ← tick f h x
    return save base x h :: (← propose base f n y t)

def mark (ms : List Mark) (i : Nat) := (ms.drop i).headD ⟨.sequence [],[]⟩
def point (base : World) (ms : List Mark) (i : Nat) := restore base (mark ms i)

def Part (base : World) (f : Frame) (ms : List Mark) (i : Nat) :=
  tick f (point base ms i) (mark ms i).task =
    some ((mark ms (i+1)).task,point base ms (i+1))

def Reaches (base : World) (f : Frame) (ms : List Mark) (i : Nat) (u : World) :=
  resume f (point base ms i) (mark ms i).task = some u

theorem join (a : Part base f ms i) (b : Reaches base f ms (i+1) u) :
    Reaches base f ms i u := stitch a b

theorem final (base : World) (f : Frame) (ms : List Mark) {i}
    (stop : (mark ms i).task = .sequence []) :
    Reaches base f ms i (point base ms i) := by
  unfold Reaches
  rw [stop];rfl

theorem beginning (start : (mark ms 0).task = .sequence ops)
    (done : Reaches base f ms 0 u) : run f (point base ms 0) ops = some u := by
  unfold Reaches at done
  rw [start] at done
  exact done

theorem chain {base : World} {f : Frame} {ms : List Mark} {ops : List Operation}
    (start : (mark ms 0).task = .sequence ops)
    (x0 : Part base f ms 0) (x1 : Part base f ms 1) (x2 : Part base f ms 2)
    (x3 : Part base f ms 3) (x4 : Part base f ms 4) (x5 : Part base f ms 5)
    (x6 : Part base f ms 6) (x7 : Part base f ms 7) (x8 : Part base f ms 8)
    (x9 : Part base f ms 9) (x10 : Part base f ms 10) (x11 : Part base f ms 11)
    (x12 : Part base f ms 12) (x13 : Part base f ms 13) (x14 : Part base f ms 14)
    (x15 : Part base f ms 15)
    (stop : (mark ms 16).task = .sequence []) :
    run f (point base ms 0) ops = some (point base ms 16) := by
  have all := final base f ms stop
  have z15 := join x15 all
  have z14 := join x14 z15
  have z13 := join x13 z14
  have z12 := join x12 z13
  have z11 := join x11 z12
  have z10 := join x10 z11
  have z9 := join x9 z10
  have z8 := join x8 z9
  have z7 := join x7 z8
  have z6 := join x6 z7
  have z5 := join x5 z6
  have z4 := join x4 z5
  have z3 := join x3 z4
  have z2 := join x2 z3
  have z1 := join x1 z2
  have z0 := join x0 z1
  exact beginning start z0

end JsProof.Test262.StringPatternValues.Parts
