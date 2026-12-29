import Test262BinaryEval
import Test262HTMLDDAIterator
import ObjectHasInstance
import ObjectHTMLDDAOperators

/-! ES2025 §13.13 and Annex B.3.6. A nullish test never invokes
ToBoolean. The arithmetic probes use primitive Number and null
operands, so even the exponentiation probe has an exact exponent
of positive zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HTMLDDANullish
open Objects
open GeneratorMeta (V num flag str)
open BinaryScript (Operator)
open HTMLDDAGetMethod (slot tag)

def fallback (a b : V) := if HTMLDDA.demand slot a .coalesce then b else a

theorem keep {a : V} (b : V) (defined : a ≠ .undef) (nonNull : a ≠ .primitive .null) :
    fallback a b = a := by
  unfold fallback
  split
  next hit =>
    rcases (HTMLDDA.nullish_coalesce slot a).mp hit with h | h
    · exact False.elim (defined h)
    · exact False.elim (nonNull h)
  · rfl

theorem retained (v : V) :
    HTMLDDA.truth slot tag = false ∧ fallback tag v = tag ∧
    HTMLDDA.typeName slot (fallback tag v) "function" = "undefined" :=
  ⟨rfl,rfl,rfl⟩

structure Probe where
  operand : Nat
  op : Operator
  otherwiseValue : Nat
  nan : Bool
  expected : V
  deriving Lean.ToExpr, Repr

def inspectNumber (probe : Probe) (v : V) : Option V := do
  let selected := fallback v (num probe.otherwiseValue)
  if !probe.nan then return selected
  let .primitive (.number x) := selected | none
  return flag x.isNaN

def calculation (p : Probe) :=
  BinaryScript.applyValues p.op (num p.operand) (.primitive .null) BinaryScript.initial

def probe (p : Probe) : Bool := Id.run do
  let some (.ok v,_) := calculation p | return false
  let some actual := inspectNumber p v | return false
  return HTMLDDA.strict actual p.expected

def Observed (p : Probe) :=
  ∃ v h actual, calculation p = some (.ok v,h) ∧ inspectNumber p v = some actual ∧
    HTMLDDA.strict actual p.expected = true

theorem observed {p} (ok : probe p = true) : Observed p := by
  cases hit : calculation p with
  | none => simp [probe,hit] at ok
  | some pair =>
    cases pair with
    | mk outcome h =>
      cases outcome with
      | error => simp [probe,hit] at ok
      | ok v =>
        cases read : inspectNumber p v with
        | none => simp [probe,hit,read] at ok
        | some actual =>
          exact ⟨v,h,actual,hit,read,by simpa only [probe,hit,read,Id.run,pure] using ok⟩

end JsProof.Test262.HTMLDDANullish
