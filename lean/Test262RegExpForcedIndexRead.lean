import Test262RegExpForcedIndexRun
import Test262RegExpScan

/-! The two exponents and the literal strings come from the source.
Only the exact callback bindings and statements interpreted in Body
are admitted. Reject line breaks after return even at a lexer cut. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForcedIndex
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text Frame library)
open Compound.Power (Engine Inputs ExactAt represents)

abbrev lexAll := RegExpScan.lexAll

def safe : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => safe ts

def pow : Reader Nat
  | .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 :: .comma ::
    .decimal e :: .rp :: ts => some (e,ts)
  | _ => none

def start : Reader Nat
  | .word "var" :: .word "r" :: .gt :: .word "/./g" :: .semi ::
    .word "var" :: .word "execWasCalled" :: .gt :: .word "false" :: .semi ::
    .word "var" :: .word "coercibleIndex" :: .gt :: .lc :: .word "valueOf" ::
    .colon :: .word "function" :: .lp :: .rp :: .lc :: .word "return" :: ts => do
      let (e,.semi :: .rc :: .comma :: .rc :: .semi :: tail) ← pow ts | none
      return (e,tail)
  | _ => none

def fields : Reader Text
  | .word "var" :: .word "result" :: .gt :: .lc :: .word "length" :: .colon ::
    .decimal 1 :: .comma :: .decimal 0 :: .colon :: .text s :: .comma ::
    .word "index" :: .colon :: .decimal 0 :: .comma :: .rc :: .semi :: ts => some (s,ts)
  | _ => none

def guardUsed : Tokens → Option Tokens
  | .word "r" :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
    .word "if" :: .lp :: .word "execWasCalled" :: .rp :: .lc :: .word "return" ::
    .word "null" :: .semi :: .rc :: ts => some ts
  | _ => none

def first : Tokens → Option Tokens
  | .word "r" :: .dot :: .word "lastIndex" :: .gt :: .word "coercibleIndex" :: .semi ::
    .word "execWasCalled" :: .gt :: .word "true" :: .semi ::
    .word "return" :: .word "result" :: .semi :: .rc :: .semi :: ts => some ts
  | _ => none

def observed (s : Text) : Reader Data
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "r" :: .lb ::
    .word "Symbol" :: .dot :: .word "replace" :: .rb :: .lp :: .text subject ::
    .comma :: .text replacement :: .rp :: .comma :: .text wanted :: .rp :: .semi ::
    ts => some (⟨s,subject,replacement,wanted⟩,ts)
  | _ => none

def cursor : Tokens → Option Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "r" :: .dot ::
    .word "lastIndex" :: .comma :: ts => do
      let (e,[.rp,.semi]) ← pow ts | none
      return e
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (safe ts)
  let (e,tail) ← start (ts.map Lex.Token.kind)
  let (s,tail) ← fields tail
  let (d,tail) ← observed s (← first (← guardUsed tail))
  return ⟨d,e,← cursor tail⟩

end JsProof.Test262.RegExpForcedIndex
