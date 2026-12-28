import Test262RegExpSplitForeignRealm
import Test262RegExpSplitBorrowRead

/-! Dynamic Function is enabled by the fresh host realm. Its entire
body is lexed independently of the outer Script. Only a plain global
assignment followed by an explicit RegExp literal return is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSplitForeign
open Values (Text)
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)
open RegExpSplitBorrow.Parser (fixed)

structure Code where
  name : String
  result : RegExpParts.Literal
  deriving Lean.ToExpr

def body : Tokens → Option Code
  | [.word name,.gt,.word "this",.semi,.word "return",.word pattern,.semi] => do
    guard (fresh fixed name)
    return ⟨name,← RegExpParts.literal pattern⟩
  | _ => none

def source (text : Text) := String.ofList (text.map Char.ofNat)

def compile (text : Text) : Option Code := do
  if Assignments.ascii (source text) = text then
    let .ok ts := RegExpScan.lexAll (source text) | none
    body (ts.map Lex.Token.kind)
  else none

def Compiled (text : Text) (c : Code) :=
  Assignments.ascii (source text) = text ∧ ∃ ts, RegExpScan.lexAll (source text) = .ok ts ∧
    body (ts.map Lex.Token.kind) = some c

theorem compiled (ok : compile text = some c) : Compiled text c := by
  unfold compile at ok
  split at ok
  next same =>
    split at ok
    next ts hit => exact ⟨same,ts,hit,ok⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpSplitForeign
