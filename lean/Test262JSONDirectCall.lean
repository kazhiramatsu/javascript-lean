import Test262JSONValue

/-! JSON.parse for closed primitive arguments. The optional local
Symbol cannot escape or be compared. Regardless of the fresh symbol
identity, ToString fails before parsing any JSON. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONDirect
open Values
open Objects.Assign (bind_some_iff)
open GeneratorMeta (ascii)

inductive Literal where
  | plain (value : Datum)
  | decimal (negative : Bool) (coefficient places : Nat)
  deriving Repr, Lean.ToExpr

def Literal.eval : Literal → Option Datum
  | .plain value => some value
  | .decimal sign n places => (Decimal.ofParts sign n (-(places : Int))).map Datum.number

def stringify : Datum → Option Text
  | .text units => some units
  | .null => some (ascii "null")
  | .undef => some (ascii "undefined")
  | .flag b => some (ascii (if b then "true" else "false"))
  | .number n => NumberText.render n
  | .big _ => none

inductive AsText : Datum → Text → Prop where
  | text : AsText (.text s) s
  | null : AsText .null (ascii "null")
  | flag : AsText (.flag b) (ascii (if b then "true" else "false"))
  | undef : AsText .undef (ascii "undefined")
  | number (printed : NumberText.spelling n = s)
      (read : NumericText.toNumber s = some (NumberText.canonical n)) : AsText (.number n) s

theorem as_text {d s} (ok : stringify d = some s) : AsText d s := by
  cases d with
  | text => cases ok; exact .text
  | null => cases ok; exact .null
  | undef => cases ok; exact .undef
  | flag => cases ok; exact .flag
  | big => cases ok
  | number n =>
    obtain ⟨printed,read⟩ := NumberText.render_iff.mp ok
    exact .number printed read

inductive Operand where
  | scalar (literal : Literal)
  | symbol (name : String)
  deriving Repr, Lean.ToExpr

abbrev Binding := Option String

def invoke (binding : Binding) : Operand → Option JSONGrammar.Result
  | .symbol name => if binding = some name then some .typeError else none
  | .scalar literal => do
    let value ← literal.eval
    let text ← stringify value
    JSONGrammar.parseText text

inductive Called (binding : Binding) : Operand → JSONGrammar.Result → Prop where
  | symbol (bound : binding = some name) : Called binding (.symbol name) .typeError
  | scalar (read : literal.eval = some v) (cast : AsText v s)
      (body : JSONGrammar.Parsed s out) : Called binding (.scalar literal) out

theorem called {binding arg out} (ok : invoke binding arg = some out) :
    Called binding arg out := by
  cases arg with
  | symbol name =>
    rw [invoke] at ok
    by_cases bound : binding = some name
    · rw [ite_eq_left bound] at ok
      cases ok
      exact .symbol bound
    · rw [ite_eq_right bound] at ok; cases ok
  | scalar literal =>
    rw [invoke] at ok
    obtain ⟨v,read,ok⟩ := bind_some_iff.mp ok
    obtain ⟨s,cast,body⟩ := bind_some_iff.mp ok
    exact .scalar read (as_text cast) (JSONGrammar.parsed_text body)

end JsProof.Test262.JSONDirect
