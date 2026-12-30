import Test262SmTargetCall

/-!
Compare an instance property assigned by a foreign constructor. The entire eval input has to form a parenthesized anonymous function expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetRealm
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype)

abbrev lex := SmTargetCall.lex

structure Program where
  code : Text
  keyName : String
  supplied : Bool
  expected : Bool
  count : Nat
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (g,t) ← cls (←take [.word "var"] ts)
  let t ← finish (←take [.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,.word "global"] t)
  let (f,t) ← cls (←take [.word "let"] t)
  guard (f != g)
  let (code,t) ← textToken (←take [.eq,.word g,.dot,.word "eval",.lp] t)
  let (n,t) ← loopHead none [f] (←finish (←take [.rp] t))
  let t ← take [.word "new",.word f,.lp] (←same t)
  let (provided,t) ← if let some u := take [.word f] t then pure (true,u)
    else do pure (false,←take [.word "undefined"] t)
  let (k,t) ← cls (←take [.rp,.dot] t)
  let (expected,t) ← booleanToken (←take [.comma] t)
  let [] ← finish (←take [.rp] t) | none
  pure ⟨code,k,provided,expected,n⟩

def body (ts : Tokens) : Option String := do
  let (x,t) ← cls (←take [.lp,.word "function",.lp] ts)
  let (k,t) ← cls (←take [.rp,.lc,.word "this",.dot] t)
  let t ← target (←take [.eq] t)
  let [] ← take [.rc,.rp] (←finish (←take [.same,.word x] t)) | none
  pure k

def decode (s : Text) := (SmStrictSyntax.tokens s).bind body

def Parsed (s : Text) (k : String) := ∃ ts, SmStrictSyntax.Spelled s ts ∧
  SmStrictSyntax.tokens s = some ts ∧ body ts = some k

theorem decode_iff {s k} : decode s = some k ↔ Parsed s k := by
  constructor
  · intro given
    obtain ⟨ts,scan,read⟩ := unpack given
    exact ⟨ts,SmStrictSyntax.spelled scan,scan,read⟩
  · rintro ⟨ts,_,scan,read⟩
    exact repack scan read

end JsProof.Test262.SmTargetRealm
