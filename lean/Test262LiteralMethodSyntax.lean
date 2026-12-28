import Test262StaticArrowRun
import Test262RuntimeLex
import Test262AsyncActivationFrame
import Test262ComputedAccessFlow
import Test262AsyncPromise
import ObjectAssignPlan

/-!
Script goals only. The lexer refuses backslashes before recognizing strict directives. Methods have their own parameter and body grammar inside the strict class static initializer. The abbreviated cases with yield and let as references require the non-strict form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
abbrev V := Objects.Value
abbrev Tokens := Runtime.Tokens
abbrev Tag := Runtime.Lexeme

def lex (s : String) : Result Tokens :=
  let cs := bytes s
  if cs.contains '\\' then reject "unsupported-token" "literal method escapes"
  else match Runtime.Lex.scan false (s.utf8ByteSize + 1) true cs with
  | none => reject "unsupported-token" "literal method"
  | some tokens => .ok tokens

inductive Kind where
  | ordinary | generator | getter | setter | asyncMethod | asyncGenerator
  deriving Repr, DecidableEq, Lean.ToExpr

def kind (generator : Bool) : Kind := if generator then .generator else .ordinary

def Kind.key : Kind → String
  | .setter | .getter => "accessor"
  | _ => "method"

inductive StaticBody where
  | literal (n : Nat)
  | arrow
  | binding (k : Kind)
  | reference (k : Kind) (value param body : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | staticBlock (body : StaticBody)
  | shorthand (name : String) (n : Nat) (expected : Option Nat)
  | label (n : Nat)
  | closure (n : Nat)
  | detached (generator strict global : Bool)
  | parameters (generator : Bool) (first second third : Nat)
  | construct
  | yieldParameter (defaulted : Bool) (value expected : Text)
  | special (evalValue argsValue evalExpected argsExpected : Nat)
  | promise
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.looseOnly : Program → Bool
  | .shorthand .. | .detached .. | .yieldParameter .. => true
  | _ => false

def Kind.staticForm : Kind → Bool
  | .setter | .ordinary | .generator => true
  | _ => false

def StaticBody.valid : StaticBody → Bool
  | .binding k | .reference k .. => k.staticForm
  | _ => true

def Program.valid (strict : Bool) (p : Program) :=
  !(strict && p.looseOnly) && match p with
  | .staticBlock b => b.valid
  | .shorthand name .. => name == "yield" || name == "let"
  | _ => true

theorem reserved (p : Program) (h : p.looseOnly = true) : Program.valid true p = false := by
  simp only [Program.valid,h]
  rfl

end JsProof.Test262.LiteralMethod
