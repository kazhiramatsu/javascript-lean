import Test262StringPatternValues
import ValueModel

/-! A retained expression can start at a literal index, the subject
length, or the final occurrence of a substring, optionally plus one.
The found-position branch is restricted to successful lastIndexOf
queries. Both its result and the following increment are exact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPatternCursor
open Objects
open StringScripts (World getter)
open Values (Text Number Datum)
open StringPatternValues (Last last last_ok)
open PrimitiveHome (key)

def lastId := StringPattern.initial.nodes.length

def initial : World :=
  let h := StringPattern.initial
  let o := (h.node StringPattern.stringProto).getD {}
  let t := h.setNode StringPattern.stringProto (o.put (key "lastIndexOf") (BoxedBrand.link lastId))
  (t.allocate (StringScripts.proto RegExpIterator.functionPrototype)).2

def Selected (s : Text) :=
  Get getter initial StringPattern.stringProto (key "lastIndexOf") (.primitive (.text s)) 3
    (.normal (.object lastId),initial)

theorem selected (s : Text) : Selected s := get_iff.mpr rfl

inductive Position where
  | fixed (n : Nat)
  | length
  | last (needle : Text) (next : Bool)
  deriving Lean.ToExpr

def increment (next : Bool) (i : Nat) := if next then i+1 else i

def eval (s : Text) : Position → Option Nat
  | .fixed n => some n
  | .length => some s.length
  | .last q extra => (last s q).map (increment extra)

inductive Evaluated (s : Text) : Position → Nat → Prop where
  | fixed : Evaluated s (.fixed n) n
  | length : (Datum.text s).read (.length false) = (Datum.number (.ofNat s.length)).out →
      Evaluated s .length s.length
  | last : Selected s → Last s q i → Evaluated s (.last q extra) (increment extra i)

theorem evaluated (ok : eval s pos = some n) : Evaluated s pos n := by
  cases pos with
  | fixed => cases ok;exact .fixed
  | length => cases ok;exact .length rfl
  | last q extra =>
    rw [eval] at ok
    cases hit : last s q with
    | none => rw [hit] at ok;cases ok
    | some j =>
      rw [hit] at ok
      cases ok
      exact .last (selected s) (last_ok hit)

def Bits (n : Nat) := (Number.ofNat n).finiteUnits = some (false,n*2^1074)

theorem exact_increment {i} (small : i ≤ 192) (next : Bool) :
    Bits i ∧ Bits (increment next i) := by
  have enough : i+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ small) (by decide)
  have bound := Nat.le_trans (Nat.le_succ i) enough
  refine ⟨Number.natural_exact bound,Number.natural_exact ?_⟩
  cases next
  · exact bound
  · exact enough

theorem last_exact {s : Text} (range : s.length ≤ 192) (ok : Evaluated s (.last q extra) n) :
    ∃ i, Last s q i ∧ n = increment extra i ∧ Bits i ∧ Bits n := by
  cases ok with
  | last _ found =>
    have small := Nat.le_trans (Nat.le_trans found.1 (Nat.sub_le ..)) range
    exact ⟨_,found,rfl,exact_increment small _⟩

end JsProof.Test262.StringPatternCursor
