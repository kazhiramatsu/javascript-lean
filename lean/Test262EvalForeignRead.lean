import Test262EvalOtherRealm

/-!
The entire outer Script is parsed, including the var eval binding inside the ordinary function. Such a binding requires non-strict code. The embedded Script is parsed separately as a complete string-valued var declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalForeign
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open FunctionNew.Read (Reader)
open AsyncFromSync (take textToken)
open EvalResult (Site Engine)
open EvalCells (Store root top localId localFrame inside readValue read_iff_value)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef fresh reference)
open AnnexProperty (allowed permit)

def text (s : Text) : V := .primitive (.text s)
def lex := AsyncFromSync.lexAll

structure Program where
  outer : Text
  code : Text
  expected : Text
  deriving Lean.ToExpr, Repr

namespace Read

def body : Reader Text := fun t => do
  let (x,t) ← textToken (← take [.word "var",.word "x",.eq] t)
  pure (x,← take [.semi] t)

def script : Reader Program := fun ts => do
  let (x,t) ← body ts
  let t ← take [.word "var",.word "result",.semi,.lp,.word "function",.lp,.rp,.lc] t
  let t ← take [.word "var",.word "eval",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp] t
  let t ← take [.dot,.word "global",.dot,.word "eval",.semi,.word "eval",.lp] t
  let (code,t) ← textToken t
  let t ← take [.rp,.semi,.word "result",.eq,.word "x",.semi,.rc,.lp,.rp,.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma] t
  let (expected,t) ← textToken t
  pure (⟨x,code,expected⟩,← take [.rp,.semi] t)

end Read

def parse (ts : Runtime.Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

def inner (s : Text) := AnnexConflict.textArgument Read.body [s]

theorem fullBody {s x} (ok : inner s = some x) :
    AnnexConflict.Decoded Read.body [s] x := AnnexConflict.text_sound ok

end JsProof.Test262.EvalForeign
