import Test262EnumerateTrapKeysRealm
import ObjectEnumerateResult
import Test262PropertyHelper
import ValueDomain

/-! Compute all trap calls and the result object without consulting
the assertions. Assertions use the log in insertion order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.EnumerateTrapKeys
open Objects Values Proxies.Recorder
open Objects.Enumerate (Trace Enumerates ResultArray)

inductive Aspect where
  | name | receiver | argc | arg (i : Nat)
  deriving Repr, Lean.ToExpr

inductive Query where
  | count
  | event (i : Nat) (field : Aspect)
  | array (field : Key)
  deriving Repr, Lean.ToExpr

structure Expect where
  query : Query
  expected : Objects.Value
  deriving Repr, Lean.ToExpr

structure Program where
  fixture : Fixture
  assertions : List Expect
  deriving Repr, Lean.ToExpr

def nth {α : Type} : List α → Nat → Option α
  | [],_ => none
  | item :: _,0 => some item
  | _ :: xs,n+1 => nth xs n

def observe (t : Store) (i : ObjectId) : Query → Option Objects.Value
  | .count => some (num t.extra.events.length)
  | .event n a => do
    let e ← nth t.extra.events.reverse n
    match a with
    | .name => return .primitive (.text e.name)
    | .receiver => return e.receiver
    | .argc => return num (← e.args).length
    | .arg j => nth (← e.args) j
  | .array k => do
    let o ← t.node i
    let .data v _ _ _ ← o.own k | none
    return v

def confirms (t : Store) (i : ObjectId) (q : Expect) : Bool :=
  match observe t i q.query with
  | some v => Test262.Properties.same v q.expected
  | none => false

def agrees (qs : List Expect) (out : Trace State) : Bool :=
  match out.result with
  | .normal i => qs.all (confirms out.heap i)
  | _ => false

def check (p : Program) : Bool :=
  match collect p.fixture with
  | some out => agrees p.assertions out
  | none => false

def Verified (p : Program) : Prop :=
  ∃ out i, Enumerates ops (initial p.fixture) (.enumerable .keys) (.object proxy) out ∧
    out.result = .normal i ∧ ResultArray ops out i ∧
    ∀ q ∈ p.assertions, observe out.heap i q.query = some q.expected

theorem satisfies {t i q} (ok : confirms t i q = true) :
    observe t i q.query = some q.expected := by
  unfold confirms at ok
  cases ran : observe t i q.query with
  | none => rw [ran] at ok; cases ok
  | some v => rw [ran] at ok; exact congrArg some ((Test262.Properties.same_iff _ _).mp ok)

theorem from_trace {p : Program} {out}
    (run : collect p.fixture = some out) (ok : agrees p.assertions out = true) : Verified p := by
  have steps := Objects.Enumerate.run_iff.mp run
  unfold agrees at ok
  cases result : out.result with
  | normal i =>
    rw [result] at ok
    exact ⟨out,i,steps,result,steps.array result,
      fun q h => satisfies ((checked_all _ _).mp ok q h)⟩
  | _ => rw [result] at ok; cases ok

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases run : collect p.fixture with
  | none => rw [run] at ok; cases ok
  | some out => rw [run] at ok; exact from_trace run ok

end JsProof.Test262.EnumerateTrapKeys
