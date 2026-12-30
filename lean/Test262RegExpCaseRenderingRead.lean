import Test262RegExpCaseRenderingRun
import Test262StringLiteralScan

/-! No flags or arbitrary RegExp source grammar here. The named value,
borrowed method and diagnostic invocation must refer to the same pair. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpCaseRendering
open Objects
open Values (Text)
open StringScripts (World State getter)
open Strings
open Strings.Casing (Direction)
open RegExpDisplay (Render Original)
open RegExpRecompile (Machine)
open RegExpReplacementRendering (compact grouped Admits admits attested)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

def lines : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => lines ts

def target : String → Option Target
  | "toLowerCase" => some ⟨false,.lower⟩
  | "toUpperCase" => some ⟨false,.upper⟩
  | "toLocaleLowerCase" => some ⟨true,.lower⟩
  | "toLocaleUpperCase" => some ⟨true,.upper⟩
  | _ => none

def declare : Tokens → Option (Text × Tokens)
  | .word "var" :: .word "__reg" :: .gt :: .word "new" :: .word "RegExp" ::
    .lp :: .text s :: .rp :: .semi :: ts => do
    guard (!s.isEmpty && s.all (fun c => (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)))
    return (s,ts)
  | _ => none

def assign : Tokens → Option (Target × Tokens)
  | .word "__reg" :: .dot :: .word dest :: .gt :: .word "String" :: .dot ::
    .word "prototype" :: .dot :: .word src :: .semi :: ts => do
    let k ← target src
    guard (dest = k.name)
    return (k,ts)
  | _ => none

def condition (k : Target) : Tokens → Option (Text × Tokens)
  | .word "if" :: .lp :: .word "__reg" :: .dot :: .word method :: .lp :: .rp ::
    .equal true true :: .text s :: .rp :: .lc :: ts => do
    guard (method = k.name)
    return (s,ts)
  | _ => none

def report (k : Target) : Tokens → Option Text
  | [.word "throw",.word "new",.word "Test262Error",.lp,.text msg,.sign false,
     .word "__reg",.dot,.word method,.lp,.rp,.rp,.semi,.rc] => do
    guard (method = k.name)
    return msg
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (lines ts)
  let (s,xs) ← declare (ts.map Lex.Token.kind)
  let (k,ys) ← assign xs
  let (expected,zs) ← condition k ys
  return ⟨k,s,expected,← report k zs⟩

end JsProof.Test262.RegExpCaseRendering
