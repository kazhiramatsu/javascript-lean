import Test262IteratorProposalOrder

/-! Ordinary iterator literals with a numeric index, optional
conditional exit and observable return behavior. Arithmetic uses
the shared binary64 operations. The precheck branch tests the old
counter and increments it only when the test succeeds. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalCounts
open Objects
open IteratorTrace (Cell Memory Response root data save stuck)
open IteratorPlan (iterProto)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (returnKey)
open Values (Number)
open GeneratorMeta (V)

structure Counts where
  index : Number := .ofNat 0
  returns : Number := .ofNat 0
  closed : Bool := false

def write (h : Memory) (c : Counts) : Memory :=
  save h {(data h) with locals :=
    [("index",true,.primitive (.number c.index)),("returns",true,.primitive (.number c.returns)),
     ("closed",true,.primitive (.flag c.closed))]}

def read (h : Memory) : Option Counts :=
  match (data h).locals with
  | [("index",true,.primitive (.number i)),("returns",true,.primitive (.number r)),
     ("closed",true,.primitive (.flag c))] => some ⟨i,r,c⟩
  | _ => none

theorem counters (h : Memory) (c : Counts) : read (write h c) = some c := rfl

inductive Test where
  | always
  | lt (n : Nat)
  | le (n : Nat)
  | equal (n : Nat)
  deriving Repr, Lean.ToExpr

def Test.holds (x : Number) : Test → Bool
  | .always => true
  | .lt n => x.lt (.ofNat n)
  | .le n => x.le (.ofNat n)
  | .equal n => x.strictEqual (.ofNat n)

inductive Exit where
  | close
  | count
  | throwMethod
  | throwGetter
  deriving Repr, Lean.ToExpr

structure Body where
  precheck : Bool
  condition : Test
  literal : Option Nat
  leave : Exit
  deriving Repr, Lean.ToExpr

def proto := IteratorProposalDirect.initial.nodes.length
def nextFn := proto + 1
def leaveFn := proto + 2
def receiver := proto + 3

def exitField : Exit → Descriptor
  | .throwGetter => .accessor (some leaveFn) none true true
  | _ => .fresh (.object leaveFn)

def source (b : Body) : Object :=
  {prototype := some iterProto,properties := [(nextKey,.fresh (.object nextFn)),
    (returnKey,exitField b.leave)]}

def home (b : Body) : Memory :=
  let h := IteratorProposalDirect.initial
  write {h with nodes := h.nodes ++ [{prototype := some root},ordinaryFunction,ordinaryFunction,source b]} {}

theorem literal (b : Body) : (home b).node receiver = some (source b) := rfl

def increment (x : Number) := Compound.ArithmeticNumber.sum x (.ofNat 1)

def emit (h : Memory) (v : Option Number) : Response :=
  let value := (v.map fun n => Objects.Value.primitive (.number n)).getD .undef
  IteratorProposalSteps.objectResult h
    [(doneKey,.fresh (.primitive (.flag v.isNone))),(valueKey,.fresh value)]

def output (b : Body) (i : Number) :=
  match b.literal with
  | none => i
  | some n => Number.ofNat n

def advance (b : Body) (h : Memory) (c : Counts) : Response :=
  if b.precheck && !b.condition.holds c.index then emit h none else
    match increment c.index with
    | none => stuck h
    | some i =>
      let t := write h {c with index := i}
      if b.precheck || b.condition.holds i then emit t (some (output b i))
      else emit t none

def reject (h : Memory) : Response :=
  let (i,t) := h.allocate {prototype := some proto}
  (.throwValue (.object i),t)

def leave (b : Body) (h : Memory) (c : Counts) : Response :=
  match b.leave with
  | .throwGetter | .throwMethod => reject h
  | .close => IteratorProposalSteps.objectResult (write h {c with closed := true}) []
  | .count =>
    match increment c.returns with
    | none => stuck h
    | some n => IteratorProposalSteps.objectResult (write h {c with returns := n}) []

def hooks (b : Body) : Assignment.Closing.Hooks Cell where
  callable _ fn := fn == nextFn || fn == leaveFn
  call fn self args h :=
    match read h with
    | none => stuck h
    | some c =>
      if self = .object receiver ∧ args = [] then
        if fn = nextFn then advance b h c
        else if fn = leaveFn then leave b h c
        else stuck h
      else stuck h

theorem stop (b : Body) (h : Memory) (c : Counts) (before : b.precheck = true)
    (out : b.condition.holds c.index = false) :
    read (advance b h c).2 = read h := by
  rw [advance,before,out]
  rfl

end JsProof.Test262.IteratorProposalCounts
