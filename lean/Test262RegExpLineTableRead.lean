import Test262RegExpLineTableRun
import Test262RegExpUnicodeScan

/-! Exact direct eval form. Only quoted entries, three distinct
bindings, an ordinary counted loop and a fixed assert.throws body
are admitted. No alternate statements can supply eval arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpLineTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number declare Declared declared)
open RegExpInvalid (syntaxCtor syntaxPrototype syntaxName)
open JsProof.Test262.RegExpLine (initial evalName)
open Objects.RegExpTrailing (diagnose Failure Bad evaluate Raised)

abbrev lexAll := RegExpUnicodeScan.lexAll

def entries : Nat → Reader (List Text)
  | _,.text s::.rb::ts | _,.text s::.comma::.rb::ts => some ([s],ts)
  | n+1,.text s::.comma::ts => do
    let (xs,ts) ← entries n ts
    return (s::xs,ts)
  | _,_ => none

def assertion (name : String) : Tokens → Bool
  | [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
     .word "function",.lp,.rp,.lc,.word "eval",.lp,.word k,.rp,
     .dot,.word "source",.semi,.rc,.rp,.semi,.rc] => k == name
  | _ => false

def loop (table : String) (xs : List Text) : Tokens → Option Program
  | .semi::.word "for"::.lp::.word "var"::.word i::.gt::.decimal 0::.semi::
    .word n::.logical .coalesce::.word a::.dot::.word "length"::.semi::
    .word j::.question::.rp::.lc::.word "var"::.word src::.gt::
    .word b::.lb::.word k::.rb::.semi::ts => do
    guard (RegExpSymbolCall.fresh ["SyntaxError","Test262Error"] table &&
      RegExpSymbolCall.fresh ["SyntaxError","Test262Error",table] i &&
      RegExpSymbolCall.fresh ["SyntaxError","Test262Error",table,i] src)
    guard (n = i ∧ j = i ∧ k = i ∧ a = table ∧ b = table)
    guard (assertion src ts)
    return ⟨table,i,src,xs⟩
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "var"::.word a::.gt::.lb::xs := ts.map Lex.Token.kind | none
  let (parts,rest) ← entries 31 xs
  loop a parts rest

end JsProof.Test262.RegExpLineTable
