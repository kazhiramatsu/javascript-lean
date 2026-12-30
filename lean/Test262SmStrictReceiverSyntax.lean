import Test262SmGeneratorSyntaxGoal
import Test262GeneratorMetaEval
import ObjectFunctionDispatch
import ObjectBoundForward
import ObjectBaseCall
import ObjectHasInstanceWalk

/-!
Script statements, method assignments and call sites. The ordinary receiver and the function-mode bit use separate syntax. A named recursive expression has a fixed two-call body and an explicit inner self-reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictReceiver
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

inductive Kind where
  | object | boolean | number | string | symbol
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Target where
  | strict | lenient | negative | recurse | strictRecurse
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.name : Target → String
  | .strict => "strict"
  | .lenient => "lenient"
  | .negative => "f"
  | .recurse => "calleeThisFun"
  | .strictRecurse => "calleeThisStrictFun"

def Target.strictBody : Target → Bool
  | .strict | .negative | .strictRecurse => true
  | _ => false

def Target.recursive : Target → Bool
  | .recurse | .strictRecurse => true
  | _ => false

def Target.mode (f : Target) (outer : Bool) := outer || f.strictBody

inductive Argument where
  | literal (v : Values.Datum)
  | global | object
  deriving Repr, Lean.ToExpr

inductive Path where
  | viaCall (x : Argument)
  | viaBind (x : Argument)
  | method (x : Argument) (computed : Bool)
  | construct
  | recursive
  deriving Repr, Lean.ToExpr

structure Observation where
  target : Target
  path : Path
  relation : Option Kind
  expected : Argument
  deriving Repr, Lean.ToExpr

inductive Instruction where
  | declare (f : Target)
  | object
  | alias (f : Target)
  | put (k : Kind) (f : Target)
  | probe (test : Observation)
  deriving Repr, Lean.ToExpr

abbrev Program := List Instruction

def target : Tokens → Option (Target × Tokens)
  | ⟨.word "strict",_⟩::t => some (.strict,t)
  | ⟨.word "lenient",_⟩::t => some (.lenient,t)
  | ⟨.word "f",_⟩::t => some (.negative,t)
  | ⟨.word "calleeThisFun",_⟩::t => some (.recurse,t)
  | ⟨.word "calleeThisStrictFun",_⟩::t => some (.strictRecurse,t)
  | _ => none

def kind : Tokens → Option (Kind × Tokens)
  | ⟨.word "Boolean",_⟩::t => some (.boolean,t)
  | ⟨.word "Number",_⟩::t => some (.number,t)
  | ⟨.word "String",_⟩::t => some (.string,t)
  | ⟨.word "Object",_⟩::t => some (.object,t)
  | _ => none

def arg : Tokens → Option (Argument × Tokens)
  | ⟨.number n,_⟩::t => some (.literal (.number (.ofNat n)),t)
  | ⟨.str s,_⟩::t => some (.literal (.text s),t)
  | ⟨.word "true",_⟩::t => some (.literal (.flag true),t)
  | ⟨.word "false",_⟩::t => some (.literal (.flag false),t)
  | ⟨.word "null",_⟩::t => some (.literal .null,t)
  | ⟨.word "undefined",_⟩::t => some (.literal .undef,t)
  | ⟨.word "obj",_⟩::t => some (.object,t)
  | ⟨.word "this",_⟩::t => some (.global,t)
  | _ => none

def ordinary := [Target.strict, Target.lenient]

def aliasName : Tokens → Option (Target × Tokens)
  | ⟨.word "strictString",_⟩::t => some (.strict,t)
  | ⟨.word "lenientString",_⟩::t => some (.lenient,t)
  | _ => none

def directive (f : Target) (ts : Tokens) :=
  if f.strictBody then take [SmGeneratorSyntax.directive,.semi] ts else some ts

def declaration (ts : Tokens) : Option (Instruction × Tokens) := do
  let (f,t) ← target ts
  guard (!f.recursive)
  let t ← directive f (← take [.lp,.rp,.lc] t)
  let t ← tight (← take [.word "return"] t)
  let t ← if f == .negative then take [.bang] t else some t
  let t ← take [.word "this"] t
  pure (.declare f,← take [.rc] (← finish t))

def recurring (ts : Tokens) : Option (Instruction × Tokens) := do
  let (f,t) ← target ts
  guard f.recursive
  let fn := Lexeme.word f.name
  let t ← take [.eq,.word "function",fn,.lp,.word "recurring",.rp,.lc] t
  let t ← directive f t
  let t ← take [.word "if",.lp,.word "recurring",.rp,.word "return"] t
  let t ← take [.word "this",.semi,.word "return"] (← tight t)
  let t ← take [fn,.lp,.word "true",.rp] (← tight t)
  pure (.declare f,← finish (← take [.rc] (← finish t)))

def varDecl : Tokens → Option (Instruction × Tokens)
  | ⟨.word "obj",_⟩::t => do
    pure (.object,← finish (← take [.eq,.lc,.rc] t))
  | ts => do
    if let some (f,t) := aliasName ts then
      return (.alias f,← finish (← take [.eq,.str (ascii f.name)] t))
    recurring ts

def install (ts : Tokens) : Option (Instruction × Tokens) := do
  let (k,t) ← kind ts
  guard (k != .object)
  let (f,t) ← target (← take [.dot,.word "prototype",.dot] t)
  guard (ordinary.contains f)
  pure (.put k f,← finish (← take [.eq,.word f.name] t))

end JsProof.Test262.SmStrictReceiver
