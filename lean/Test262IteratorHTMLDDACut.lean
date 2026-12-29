import Test262IteratorHTMLDDAEval

/-! Replay four statements at a time. Each equality checks the
entire lexical environment, heap, iterator registers and the exact
remaining statements. A candidate is rejected if any state outside
this image changed or if execution has not finished. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorHTMLDDA
open Objects
open IteratorTrace (data)

abbrev State := List Command × Env

def block : Nat → State → Option State
  | 0,s => some s
  | _+1,([],s) => some ([],s)
  | n+1,(c::cs,s) => do block n (cs,← execute s c)

theorem block_back {n : Nat} {s t : State} {u : Env}
    (ok : block n s = some t) (rest : run t.2 t.1 = some u) :
    run s.2 s.1 = some u := by
  induction n generalizing s with
  | zero => cases ok; exact rest
  | succ n ih =>
    obtain ⟨_|⟨c,cs⟩,h⟩ := s
    · cases ok; exact rest
    · rw [block] at ok
      obtain ⟨_,ran,after⟩ := Assign.bind_some_iff.mp ok
      change run h (c :: cs) = some u
      rw [run,ran]
      exact ih after

structure Image where
  pending : List Command
  names : Names
  nodes : List Object
  sequences : List (ObjectId × List Values.Datum)
  deriving Lean.ToExpr

def image (s : State) : Image :=
  ⟨s.1,s.2.1,s.2.2.nodes.drop initial.nodes.length,(data s.2.2).sequences⟩

def Image.expand (i : Image) : State :=
  let regs := {data initial with sequences := i.sequences}
  (i.pending,i.names,⟨initial.nodes ++ i.nodes,{initial.extra with data := regs}⟩)

structure Ticket where
  one : Image
  two : Image
  three : Image
  four : Image
  five : Image
  six : Image
  deriving Lean.ToExpr

def start (p : Program) : State := (p.body,[],initial)

def propose (p : Program) : Option Ticket := do
  let a ← block 4 (start p)
  let b ← block 4 a
  let c ← block 4 b
  let d ← block 4 c
  let e ← block 4 d
  let f ← block 4 e
  guard f.1.isEmpty
  return ⟨image a,image b,image c,image d,image e,image f⟩

theorem replay {p : Program} {c : Ticket}
    (one : block 4 (start p) = some c.one.expand)
    (two : block 4 c.one.expand = some c.two.expand)
    (three : block 4 c.two.expand = some c.three.expand)
    (four : block 4 c.three.expand = some c.four.expand)
    (five : block 4 c.four.expand = some c.five.expand)
    (six : block 4 c.five.expand = some c.six.expand)
    (finished : c.six.pending = []) : check p = true := by
  have last : run c.six.expand.2 c.six.expand.1 = some c.six.expand.2 := by
    change run _ c.six.pending = _
    rw [finished]
    rfl
  have whole := block_back one (block_back two (block_back three
    (block_back four (block_back five (block_back six last)))))
  change (run (start p).2 (start p).1).isSome = true
  rw [whole]
  rfl

end JsProof.Test262.IteratorHTMLDDA
