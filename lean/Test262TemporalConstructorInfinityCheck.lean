import Test262TemporalConstructorInfinityAttempt

/-!
Check the direct calls and all observer rows with the same conversion semantics. The lexical labels supplied by the script determine the expected log. No exception counts without an explicit nonfinite value at an admissible argument position.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}

def target (f : Family) := TemporalBuiltin.Target.ctor f.name

def accepts (f : Family) (monitor : Bool) (as : List Arg) (expected : List Text) : Bool :=
  shaped f monitor as &&
    match untilError as with
    | none => false
    | some log => TemporalObserved.agrees (labels log) expected

def initial (f : Family) (d : Direct) := decide (d.family = f) && accepts f false d.args []
def trial (f : Family) (row : Row) :=
  decide (row.factories.length ≤ Arrays.maxLength ∧ row.expected.length ≤ Arrays.maxLength) &&
    accepts f true row.factories row.expected

def check (p : Program) : Bool :=
  (target p.target).admitted &&
    decide (0 < p.first.length ∧ 0 < p.rows.length ∧ p.rows.length ≤ 10) &&
    p.first.all (initial p.target) && p.rows.all (trial p.target)

structure Accepted (f : Family) (mon : Bool) (xs : List Arg) (expected : List Text) : Prop where
  shape : shaped f mon xs = true
  exact : xs.all Arg.exact = true
  outcome : ∃ es, Prefix xs es ∧ labels es = expected

theorem accepted {expected} (ok : accepts f mon xs expected = true) :
    Accepted f mon xs expected := by
  unfold accepts at ok
  rw [Bool.and_eq_true] at ok
  have shape := ok.1
  have hit := ok.2
  rw [shaped,Bool.and_eq_true] at shape
  refine ⟨ok.1,safe shape.2,?_⟩
  split at hit
  · cases hit
  · exact ⟨_,stops (by assumption),TemporalObserved.agrees_iff.mp hit⟩

theorem Accepted.layout {expected} (h : Accepted f mon xs expected) :
    minimum f ≤ xs.length ∧ xs.length ≤ width f ∧ placed f mon 0 xs = true := by
  have ok := h.shape
  rw [shaped,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.2⟩

theorem Accepted.size {expected} (h : Accepted f true xs expected) :
    xs.length = width f ∨ (f = .dateTime ∧ xs.length = 3) := by
  have ok := h.shape
  rw [shaped,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at ok
  exact of_decide_eq_true (ok.1.2.resolve_left (by decide))

end JsProof.Test262.TemporalConstructorInfinity
