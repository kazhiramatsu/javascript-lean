import Test262ScopeEvalInstantiation
import Test262AsyncEdgeComplete
import Test262BindingLex

/-!
Only a sloppy, closed Script with a non-arrow async callable is admitted. The generator callback is passed to assert.throws. The ordinary function instead returns a promise and has a two-reaction client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
abbrev Modes := Destructuring.Write.Modes
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll
abbrev Text := Values.Text

inductive Form where
  | declaration
  | expression (named : Bool)
  | method
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Position where
  | before | after | absent
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | empty | function | lexical | variable
  deriving Repr, Lean.ToExpr, DecidableEq

structure Function where
  form : Form
  generator : Bool
  position : Position
  text : Text
  body : Body
  deriving Repr, Lean.ToExpr

inductive Constructor where
  | syntax | reference | type
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Order where
  | exceptionFirst | propertyFirst
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Client where
  | immediate
  | rejection (order : Order)
  deriving Repr, Lean.ToExpr, DecidableEq

def Client.promise : Client → Bool
  | .immediate => false
  | .rejection .. => true

structure Program where
  target : Function
  client : Client
  expected : Constructor
  deriving Repr, Lean.ToExpr

def Program.fits (p : Program) (promise : Bool) : Bool :=
  p.client.promise == promise && p.target.generator != promise

theorem fits_iff (p : Program) (promise : Bool) : p.fits promise = true ↔
    p.client.promise = promise ∧ p.target.generator = !promise := by
  unfold Program.fits
  cases promise <;> cases p.client.promise <;> cases p.target.generator <;> decide

end JsProof.Test262.AsyncEvalParams
