import Test262SmClassLabelsHelper
import Test262SmClassMembersNames
import ObjectDelete

/-!
Script-level commands keep declaration and reference names distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)

abbrev lex := SmClassMembers.lex
abbrev piece := SmClassMembers.piece
abbrev scheme := SmClassMembers.scheme

inductive Shape where
  | declaration | expression | assignment
  deriving Lean.ToExpr, DecidableEq

inductive Member where
  | method
  | getter (computed : Bool) (value : Text)
  | setter
  deriving Lean.ToExpr

structure Layout where
  form : Shape
  label : String
  parent : Option String
  hasCtor : Bool
  fields : List Member
  deriving Lean.ToExpr

structure Claim where
  label : String
  expected : Option Text
  hasValue : Bool
  getter : Bool
  setter : Bool
  callable : Bool
  deriving Lean.ToExpr

inductive Command where
  | temp | helper
  | declare (layout : Layout)
  | check (claim : Claim)
  | remove (label : String)
  deriving Lean.ToExpr

abbrev Program := List Command

end JsProof.Test262.SmClassLabels
