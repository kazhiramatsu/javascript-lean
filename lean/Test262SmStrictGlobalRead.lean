import Test262SmStrictWritesOperation
import Test262SmStrictWritesEval
import Test262SmStrictSyntaxTarget

/-!
Read the three paired probes and the full object factory. All evaluated code comes from cooked literals. Parse the string produced by both additions as a fresh eval Script and require a strict inner function in a non-strict with statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictGlobal
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Objects.Compound.Env (Context Record Resolves resolve_iff)
open SmStrictSyntax (analyze Shape Decoded decoded_iff directive)


abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

inductive Test where
  | normal | reference | compile
  deriving DecidableEq, Lean.ToExpr

structure Pair where
  source : Text
  first : Test
  second : Test
  deriving Lean.ToExpr

structure Program where
  missing : Pair
  declared : Pair
  compiled : Pair
  opening : Text
  closing : Text
  attempts : List Text
  deriving Lean.ToExpr

def test : Tokens → Option (Test × Tokens)
  | ⟨.word "completesNormally",_⟩::t => some (.normal,t)
  | ⟨.word "parsesSuccessfully",_⟩::t => some (.compile,t)
  | ⟨.word "raisesException",_⟩::t => do
    pure (.reference,← take [.lp,.word "ReferenceError",.rp] t)
  | _ => none

def paired (ts : Tokens) : Option (Pair × Tokens) := do
  let (source,t) ← textToken (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "testLenientAndStrict",.lp] ts)
  let (loose,t) ← test (← take [.comma] t)
  let (strict,t) ← test (← take [.comma] t)
  -- Arguments are evaluated from left to right. The helper invokes the
  -- last argument first, and skips the other one on a false result.
  pure (⟨source,strict,loose⟩,← take [.rp,.comma,.word "true",.rp,.semi] t)

def factory (ts : Tokens) : Option Tokens := do
  let (x,t) ← textToken (← take [.word "function",.word "obj",.lp,.rp,.lc,
    .word "var",.word "o",.eq,.lc,.word "x",.colon,.number 1,.comma,.word "y",.colon,
    .number 1,.rc,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "o",.comma] ts)
  guard (x = ascii "x")
  let t ← take [.comma,.lc,.word "writable",.colon,.word "false",.rc,.rp,.semi,
    .word "return"] t
  take [.word "o",.semi,.rc] (← tight t)

def attempts : Nat → Tokens → Option (List Text)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← textToken (← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "raisesException",.lp,.word "TypeError",.rp,.lp,.word "in_strict_with",.lp] t)
    let tail ← take [.rp,.rp,.comma,.word "true",.rp,.semi] t
    pure (s::(← attempts n tail))

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← paired ts
  let (b,t) ← paired t
  let (c,t) ← paired t
  let t ← take [.word "function",.word "in_strict_with",.lp,.word "expr",.rp,.lc,
    .word "return"] (← factory t)
  let (l,t) ← textToken (← tight t)
  let (r,t) ← textToken (← take [.plus,.word "expr",.plus] t)
  pure ⟨a,b,c,l,r,← attempts 24 (← take [.semi,.rc] t)⟩

inductive Subject where | missing | declared | compiled

def Subject.lhs : Subject → List Lexeme
  | .missing => [.word "undeclared"]
  | .declared => [.word "var",.word "var_declared",.semi,.word "var_declared"]
  | .compiled => [.word "undeclared_at_compiletime"]

def operand (a : Subject) : Shape (Bool × Nat) := fun strict t => do
  let (n,t) ← numberToken (← take [.eq] (← take a.lhs t))
  let [] ← finish t | none
  pure (strict,n)

inductive Action where
  | assignments (first second : Nat)
  | update (operation : Objects.Update.Operation)

def act (ts : Tokens) : Option (Action × Tokens) := do
  let pre := SmStrictSyntax.update ts
  let t ← take [.word "x"] ((pre.map Prod.snd).getD ts)
  if let some rest := take [.eq] t then
    guard pre.isNone
    let (n,t) ← numberToken rest
    let (k,t) ← numberToken (← take [.semi,.word "y",.eq] t)
    return (.assignments n k,← take [.semi] t)
  let (up,t) ← match pre with
    | some (up,_) => some (up,t)
    | none => do SmStrictSyntax.update (← tight t)
  pure (.update ⟨if up then .inc else .dec,if pre.isSome then .before else .after⟩,
    ← take [.semi] t)

def wrapped : Shape Action := fun strict ts => do
  guard (!strict)
  let (op,t) ← act (← take [.word "with",.lp,.word "obj",.lp,.rp,.rp,.lc,
    .lp,.word "function",.lp,.rp,.lc,SmGeneratorSyntax.directive,.semi] ts)
  let [] ← take [.rc,.rp,.lp,.rp,.semi,.rc] t | none
  pure op

def Program.code (p : Program) (s : Text) := (p.opening ++ s) ++ p.closing

end JsProof.Test262.SmStrictGlobal
