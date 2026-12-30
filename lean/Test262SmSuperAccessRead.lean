import Test262SmSuperSyntax
import Test262SuperMethodScope
import ObjectSuperReference
import ObjectClassDefine
import Test262SmSuperSpreadRead
import Test262TargetSuperClass

/-!
The same closed SuperProperty can occur inside eval or after an empty eval. Preserve the lexical distinction between an arrow and a nested ordinary function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAccess
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)


abbrev lex := SmClassEval.lex

inductive Program where
  | arrow (className : String) (emptyFirst : Bool) (source : Text)
  | nested (source : Text)
  deriving Lean.ToExpr

def evalArg (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word "eval",.lp] ts)
  pure (s,← take [.rp] t)

def arrow (t : Tokens) : Option Tokens := do take [.arrow] (← tight (← take [.lp,.rp] t))

def positive (ts : Tokens) : Option Program := do
  let (c,t) ← cls (← take [.word "class"] ts)
  let t ← take [.lc,.word "constructor",.lp,.rp,.lc,.rc,.word "method",.lp,.rp,.lc,
    .word "return"] t
  let t ← arrow (← take [.lp] (← tight t))
  let expression := take [.lp] t
  let (s,t) ← evalArg (expression.getD t)
  let t ← if expression.isSome then take [.comma,.word "super",.dot,.word "toString",.rp] t else some t
  let t ← take [.rc,.rc] (← finish (← take [.rp] t))
  let [] ← finish (← take [.word "assert",.dot,.word "sameValue",.lp,.word "new",.word c,.lp,.rp,
    .dot,.word "method",.lp,.rp,.lp,.rp,.comma,.word "Object",.dot,.word "prototype",.dot,
    .word "toString",.rp] t) | none
  pure (.arrow c expression.isSome s)

def nested (ts : Tokens) : Option Program := do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma] ts)
  let (s,t) ← evalArg (← take [.lp,.lc,.word "method",.lp,.rp,.lc,.lp,.word "function",.lp,.rp,.lc] t)
  let t ← finish (← take [.rc,.rp,.lp,.rp] (← finish t))
  let [] ← finish (← take [.rc,.rc,.rp,.dot,.word "method",.lp,.rp,.rp] t) | none
  pure (.nested s)

def parse (ts : Tokens) := if (take [.word "class"] ts).isSome then positive ts else nested ts

-- Parse the actual cooked string, separately from the outer Script. A
-- recognized empty Script never contains a SuperProperty. Any extra
-- statement or unsupported expression remains outside this fragment.
inductive Source where
  | empty | toString
  deriving Lean.ToExpr, DecidableEq

def inner (ts : Tokens) : Option Source := do
  if ts.isEmpty then return .empty
  let [] ← finish (← take [.word "super",.dot,.word "toString"] ts) | none
  pure .toString

def decode (s : Text) := (SmStrictSyntax.tokens s).bind inner
def Parsed (s : Text) (e : Source) := ∃ ts, SmStrictSyntax.Spelled s ts ∧
  SmStrictSyntax.tokens s = some ts ∧ inner ts = some e

theorem decode_iff {s e} : decode s = some e ↔ Parsed s e := by
  constructor
  · intro yes
    obtain ⟨ts,lexed,parsed⟩ := unpack yes
    exact ⟨ts,SmStrictSyntax.spelled lexed,lexed,parsed⟩
  · rintro ⟨_,_,lexed,parsed⟩
    exact repack lexed parsed

end JsProof.Test262.SmSuperAccess
