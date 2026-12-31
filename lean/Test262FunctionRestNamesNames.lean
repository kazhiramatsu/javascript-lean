import Test262SmStrictFormalsRules
import Test262FunctionComputedNameNumber

/-! Checks for a BindingIdentifier in a terminal rest parameter.
The only admitted names are ordinary ASCII identifiers in non-strict
Script outside async functions and generators. Strictness is inherited
in direct eval. Strict future words and restricted writes are distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

inductive Name where
  | yieldName | evalName | letName
  deriving Lean.ToExpr

def Name.text : Name → String
  | .yieldName => "yield"
  | .evalName => "eval"
  | .letName => "let"

def Name.req (n : Name) : Names.Requirement := ⟨.binding,⟨n.text,false⟩⟩

inductive Form where
  | arrow | ordinary
  deriving Lean.ToExpr

def Form.signature (k : Form) (n : Name) (strict : Bool) : SmStrictFormals.Form :=
  match k with
  | .arrow => ⟨strict,false,.arrow,none,[.rest [n.text]]⟩
  | .ordinary => ⟨strict,false,.function,some "r",[.simple "x",.rest [n.text]]⟩

def Form.required (k : Form) := match k with | .arrow => 0 | .ordinary => 1

def reason : Name → Names.NameReason
  | .evalName => .restrictedWrite
  | .yieldName | .letName => .strictWord

theorem admitted (k : Form) (n : Name) :
    (k.signature n false).Legal ∧ Names.Permitted false n.req ∧
    Bindings.RestProduction .formals .identifier .closing := by
  refine ⟨(SmStrictFormals.legal_iff _).mp ?_,⟨?_,(fun h => nomatch h),
    (fun h => nomatch h)⟩,.formals⟩
  · cases k <;> cases n <;> rfl
  · cases n <;> rfl

theorem rejected (n : Name) :
    Names.violation true n.req = some (reason n) ∧ ¬ Names.Permitted true n.req := by
  have hit : Names.violation true n.req = some (reason n) := by cases n <;> rfl
  refine ⟨hit,fun allowed => ?_⟩
  rw [allowed.accepted] at hit
  cases hit

end JsProof.Test262.FunctionRestNames
