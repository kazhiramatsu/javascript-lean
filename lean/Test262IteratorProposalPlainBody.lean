import Test262IteratorProposalPlainFields
import Test262IteratorProposalReenterRealm

/-! Two closure bodies sharing the same source getter semantics.
The plain literal decrements before testing. The inherited-method
literal tests before decrement, so the final value can be minus one.
The getter counter is an event register when the source omits it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalPlain
open Objects
open Values (Number)
open IteratorTrace (Memory Response data save stuck root)
open IteratorProposalGetter (receiver callback record literal obtainFn)
open IteratorProposalCounts (increment emit)
open IteratorProposalReenter (increment_one)

structure Body where
  initial : Nat
  early : Bool
  deriving Repr, Lean.ToExpr

structure Cell where
  gets : Number
  index : Number

def read (h : Memory) : Option Cell :=
  match (data h).locals with
  | [("gets",_,.primitive (.number n)),("index",_,.primitive (.number x))] => some ⟨n,x⟩
  | _ => none

def write (h : Memory) (c : Cell) : Memory :=
  save h {(data h) with locals :=
    [("gets",true,.primitive (.number c.gets)),("index",true,.primitive (.number c.index))]}

def parent (b : Body) := if b.early then IteratorPlan.iterProto else root
def home (b : Body) := write (literal (parent b)) ⟨.ofNat 0,.ofNat 0⟩

def init (b : Body) (h : Memory) : Memory :=
  match (read h).bind (fun c => increment c.gets) with
  | some g => write h ⟨g,.ofNat b.initial⟩
  | none => (stuck h).2

def decrement (n : Number) := Compound.ArithmeticNumber.sum n (.ofInt (-1))

def call (b : Body) (h : Memory) (c : Cell) : Response :=
  if b.early && c.index.lt (.ofNat 0) then emit h none
  else
    match decrement c.index with
    | none => stuck h
    | some n =>
      let t := write h {c with index := n}
      if b.early || n.ge (.ofNat 0) then emit t (some n)
      else emit t none

def body (b : Body) (h : Memory) : Response :=
  match read h with
  | some c => call b h c
  | none => stuck h

def ops (b : Body) := IteratorProposalGetter.hooks (init b) (body b)

def state (b : Body) (h : Memory) := (obtainFn (init b) h).2

set_option exponentiation.threshold 4096 in
theorem created (b : Body) :
    (init b (home b)).node callback = none ∧
    Iteration.Captured (ops b) (home b) receiver (.normal record,state b (home b)) ∧
    read (state b (home b)) = some ⟨.ofNat 1,.ofNat b.initial⟩ := by
  have before : read (home b) = some ⟨.ofNat 0,.ofNat 0⟩ := rfl
  have start : init b (home b) = write (home b) ⟨.ofNat 1,.ofNat b.initial⟩ := by
    unfold init
    rw [before]
    dsimp only [Option.bind]
    rw [increment_one]
  have found := IteratorProposalGetter.captured (proto := parent b) (h := home b) rfl
    (init b) (body b) (by rw [start]; rfl)
  refine ⟨found.1,found.2,?_⟩
  unfold state obtainFn
  rw [start]
  rfl

theorem prechecked {b : Body} {h : Memory} {c : Cell} (early : b.early = true)
    (negative : c.index.lt (.ofNat 0) = true) : call b h c = emit h none := by
  rw [call,early,negative]
  rfl

theorem counted_down {b : Body} {h : Memory} {c : Cell} {x : Number}
    (late : b.early = false) (sub : decrement c.index = some x) :
    call b h c = emit (write h {c with index := x}) (if x.ge (.ofNat 0) then some x else none) := by
  rw [call,late,sub]
  dsimp only
  cases (x.ge (.ofNat 0)) <;> rfl

end JsProof.Test262.IteratorProposalPlain
