import Test262IteratorProposalGroups

/-! Projection of a generator with initial Number zero and an untested
for loop. The natural count is the number of previous yields. At the
first request the initializer runs. At each subsequent request the
previously suspended frame executes prefix increment before yielding.
The proof uses only the exact-integer range, including the 2^53 edge. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalInfinite
open Objects
open Values (Number)
open IteratorTrace (root)
open IteratorCrossBrand (nextFn leaveFn ownProto genFn)
open GeneratorMeta (key)

structure State where
  count : Nat
  closed : Bool

abbrev Memory := Heap State
abbrev Answer := Outcome State Objects.Value

def input : Memory := ⟨IteratorProposal.initial.nodes,⟨0,false⟩⟩
def id := input.nodes.length
def home := (input.allocate {prototype := some ownProto}).2
def record : Iteration.Record := ⟨id,.object nextFn⟩

def num (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def result (h : Memory) (v : Objects.Value) (done : Bool) : Answer :=
  let o := IteratorResult.create h root v done
  (.normal (.object o.1),o.2)

def resumed (h : Memory) : Memory := {h with extra := ⟨h.extra.count+1,false⟩}
def emitted (h : Memory) := IteratorResult.create (resumed h) root (num h.extra.count) false

def next (h : Memory) : Answer :=
  if h.extra.closed then result h .undef true
  else result (resumed h) (num (min h.extra.count (2^53))) false

def leave (h : Memory) : Answer :=
  result {h with extra := ⟨h.extra.count,true⟩} .undef true

def hooks : Assignment.Closing.Hooks State where
  callable _ f := f == nextFn || f == leaveFn
  call f self args h :=
    if self = .object id ∧ args = [] then
      if f = nextFn then next h else if f = leaveFn then leave h else (.typeError,h)
    else (.typeError,h)

def context : Iteration.Guard.Context State := ⟨hooks,0,fun _ => none,fun h => (.undef,h)⟩

theorem exact_increment {n : Nat} (bound : n ≤ ArraySearch.limit) :
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    (Number.ofNat (n+1)).finiteUnits = some (false,n*2^1074 + 2^1074) := by
  have safe : n+1 ≤ 2^53 := Nat.succ_le_succ bound
  rw [Number.natural_exact (Nat.le_of_succ_le safe),Number.natural_exact safe,Nat.succ_mul]
  exact ⟨rfl,rfl⟩

theorem equal_iff {m n : Nat} (left : m ≤ 2^53) (right : n ≤ 2^53) :
    ArraySearch.equal .includes (num m) (num n) = true ↔ m = n := by
  have eq := Number.strict_int_iff (a := .ofNat m) (b := .ofNat n) left right
  change (Number.ofNat m).strictEqual (Number.ofNat n) = true ↔ _ at eq
  simp only [Number.strictEqual, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Number.isNaN_iff, Number.natural_not_nan, not_false_eq_true, true_and, Int.ofNat.injEq] at eq
  exact eq

theorem generated :
    Get hooks.call input genFn (key "prototype") (.object genFn) input.nodes.length
      (.normal (.object ownProto),input) ∧ input.node id = none ∧
    input.allocate {prototype := some ownProto} = (id,home) :=
  ⟨IteratorPlan.static_get rfl _,input.allocate_fresh {prototype := some ownProto},rfl⟩

end JsProof.Test262.IteratorProposalInfinite
