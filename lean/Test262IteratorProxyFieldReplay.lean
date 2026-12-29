import Test262IteratorProxyFieldRun

/-! Untrusted checkpoint proposals for the closed positive loop.
A certificate checks every full heap transition. A lost method or a
corrupt intermediate log changes the equality checked by the kernel. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyField
open Objects
open GeneratorMeta (V)
open IteratorTrace (Frame Memory data Code)
open Iteration.Helper (Cursor Phase)
open IteratorTrap (Graph)

structure Stamp where
  id : ObjectId
  source : ObjectId
  next : V
  cursor : Cursor
  phase : Nat
  deriving Lean.ToExpr

def stamp (x : ObjectId × Frame) : Stamp :=
  let f := x.2
  let n := match f.phase with
    | .suspendedStart => 0
    | .suspendedYield _ => 1
    | .executing => 2
    | .completed => 3
  ⟨x.1,f.outer.iterator,f.outer.method,f.cursor,n⟩

def Stamp.expand (s : Stamp) : ObjectId × Frame :=
  let phase : Phase := match s.phase with
    | 0 => .suspendedStart
    | 1 => .suspendedYield none
    | 2 => .executing
    | _ => .completed
  (s.id,⟨⟨s.source,s.next⟩,s.cursor,phase⟩)

structure Image where
  done : Bool
  nodes : List Object
  bindings : List (ObjectId × ObjectId × ObjectId)
  frames : List Stamp
  deriving Lean.ToExpr

def image (x : Point) : Image :=
  let base := IteratorProxyMap.initial
  let regs := data x.2
  let methods := regs.methods.filterMap fun item =>
    match item.2 with
    | .item fn receiver => some (item.1,fn,receiver)
    | _ => none
  ⟨x.1,x.2.nodes.drop base.nodes.length,methods,regs.frames.map stamp⟩

def Image.expand (x : Image) : Point :=
  let base := IteratorProxyMap.initial
  let captured := x.bindings.map fun b => (b.1,Code.item b.2.1 b.2.2)
  let methods := captured ++ (data base).methods
  let frames := x.frames.map Stamp.expand
  let extra := {base.extra with data := {data base with methods,frames}}
  (x.done,⟨base.nodes ++ x.nodes,extra⟩)

structure Ticket where
  log : ObjectId
  target : ObjectId
  receiver : ObjectId
  helper : ObjectId
  start : Image
  one : Image
  two : Image
  three : Image
  four : Image
  five : Image
  deriving Lean.ToExpr

def Ticket.graph (c : Ticket) : Graph :=
  IteratorProxyMap.graph c.log c.target c.receiver

def propose (p : Program) : Option Ticket := do
  let (q,id,x) ← begin p
  let advance := tick q p.limit id
  let a ← advance x
  let b ← advance a
  let c ← advance b
  let d ← advance c
  let e ← advance d
  return ⟨q.relay.log,q.target,q.proxy,id,image x,image a,image b,image c,image d,image e⟩

def last (p : Program) (c : Ticket) : Option Values.Text := do
  let z ← drain c.graph p.limit c.helper 0 c.five.expand
  joined z c.log p.separator

theorem replay {p : Program} {c : Ticket}
    (first : begin p = some (c.graph,c.helper,c.start.expand))
    (one : tick c.graph p.limit c.helper c.start.expand = some c.one.expand)
    (two : tick c.graph p.limit c.helper c.one.expand = some c.two.expand)
    (three : tick c.graph p.limit c.helper c.two.expand = some c.three.expand)
    (four : tick c.graph p.limit c.helper c.three.expand = some c.four.expand)
    (five : tick c.graph p.limit c.helper c.four.expand = some c.five.expand)
    (endLog : last p c = some p.goal) : check p = true := by
  have ran : drain c.graph p.limit c.helper 5 c.start.expand =
      drain c.graph p.limit c.helper 0 c.five.expand := by
    rw [drain.eq_2,one,Option.bind_some,drain.eq_2,two,Option.bind_some,drain.eq_2,three,
      Option.bind_some,drain.eq_2,four,Option.bind_some,drain.eq_2,five,Option.bind_some]
  apply decide_eq_true
  rw [execute,first]
  change (drain c.graph p.limit c.helper 5 c.start.expand).bind
    (fun z => joined z c.log p.separator) = some p.goal
  rw [ran]
  exact endLog

end JsProof.Test262.IteratorProxyField
