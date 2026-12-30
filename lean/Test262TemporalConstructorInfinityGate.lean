import Test262TemporalConstructorInfinityPrepare

/-!
For finite prefixes the binary64 encoding is exact and the truncation returns the original integer. The helper uses the real exotic-to-primitive lookup and the ordinary numeric hint. Its primitive result prevents the fallback toString access.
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

def Arg.exact : Arg → Bool
  | .plain x | .observer x _ => x.exact
  | .calendar => true

theorem safe (ok : placed f mon k xs = true) : xs.all Arg.exact = true := by
  induction xs generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [placed] at ok
    rw [Bool.and_eq_true] at ok
    rw [List.all_cons,ih ok.2,Bool.and_true]
    have first := ok.1
    cases a with
    | calendar => rfl
    | plain | observer =>
      dsimp only at first
      rw [Bool.and_eq_true] at first
      exact first.2

theorem finite (ok : (Scalar.finite n).exact = true) :
    (Number.ofNat n).finiteUnits = some (false,n * 2^1074) ∧
      Increment.truncate (.ofNat n) = some (n : Int) := by
  have eq := Literal.exact_value (x := .integer n) ok
  change (Number.ofInt n).finiteUnits =
    some (decide ((n : Int) < 0),(n : Int).natAbs * 2^1074) at eq
  have yes : (Number.ofNat n).finiteUnits = some (false,n*2^1074) := by
    rw [decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg n))] at eq
    exact eq
  refine ⟨yes,?_⟩
  rw [Increment.truncate,yes]
  dsimp only [Bind.bind,Option.bind,Increment.whole]
  rw [Nat.mul_div_cancel n (by decide : 0 < 2^1074)]
  rfl

def Arg.result : Arg → V
  | .calendar => isoValue
  | .plain x | .observer x _ => .primitive (.number x.number)

inductive Fetched (sym : SymbolId) (w : World S) (log : Log) :
    V → V → World S → Log → Prop where
  | primitive {v : Values.Datum} : Fetched sym w log (.primitive v) (.primitive v) w log
  | get {q : Hook} {t : World S} {es : Log} :
      NumberHook.Ready q w → q.symbol = sym → NumberHook.Observed q w log t es →
      Fetched sym w log (.object q.receiver) (.primitive (.number q.result)) t es

theorem accessed (ready : Prepared sym w x v) (log : Log) :
    ∃ t, Fetched sym w log v x.result t (log ++ x.effects) ∧ w.extendsHeap t := by
  cases ready with
  | calendar =>
    rw [show Arg.calendar.effects = [] from rfl,List.append_nil]
    exact ⟨_,.primitive,World.unchanged _⟩
  | @plain a =>
    rw [show (Arg.plain a).effects = [] from rfl,List.append_nil]
    exact ⟨_,.primitive,World.unchanged _⟩
  | @observer a label q ready symbol name result =>
    have seen := NumberHook.observed ready log
    rw [NumberHook.events,name] at seen
    rw [Arg.result,← result]
    exact ⟨_,.get ready symbol seen,World.push_preserves _ _ _⟩

inductive Continue : Arg → Prop where
  | calendar : Continue .calendar
  | numeric {a n} : a.item = some (.finite n) →
      (Number.ofNat n).finiteUnits = some (false,n * 2^1074) →
      Increment.truncate (.ofNat n) = some (n : Int) → Continue a

theorem proceeds (ok : x.exact = true) (next : ∀ sign, x.item ≠ some (.inf sign)) :
    Continue x := by
  cases x with
  | calendar => exact .calendar
  | plain a | observer a =>
    cases a with
    | finite n => exact .numeric rfl (finite (n := n) ok).1 (finite (n := n) ok).2
    | inf sign => exact (next sign rfl).elim

end JsProof.Test262.TemporalConstructorInfinity
