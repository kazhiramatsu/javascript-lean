import Test262RegExpFactoryRenderingRun
import Test262StringLiteralScan

/-! The scan preserves line terminators for the restricted return.
Flags stay in the code-unit subset and the accepted pattern shapes
have no escapes or assertion-side conversion effects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpFactoryRendering
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpDisplay (Render Original)
open RegExpReplacementRendering (compact grouped install validPair paired Pair)
open RegExpConstructor (raw ready protoKey sourceKey Converted Initialized)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

def lines : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => lines ts

def finish : Tokens → Option Tokens
  | .rp :: .semi :: ts | .comma :: .text _ :: .rp :: .semi :: ts => some ts
  | _ => none

def letter (c : Nat) := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def safe : Text → Bool
  | [x,43] => letter x
  | [91,x,45,y,93,42] => letter x && letter y && x ≤ y
  | _ => false

def argument : Tokens → Option (Argument × Tokens)
  | .word "var" :: .word "__re" :: .gt :: .text s :: .semi ::
    .word "var" :: .word "__instance" :: .gt :: .word "RegExp" :: .lp ::
    .word "__re" :: .comma :: .text f :: .rp :: .semi :: ts => some (.saved s f,ts)
  | .word "var" :: .word "__instance" :: .gt :: .word "RegExp" :: .lp ::
    .lc :: .word "toString" :: .colon :: .word "function" :: .lp :: .rp ::
    .lc :: .word "return" :: .text s :: .semi :: .rc :: .rc ::
    .comma :: .text f :: .rp :: .semi :: ts => some (.converter s f,ts)
  | .word "var" :: .word "__re" :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
    .word "null" :: .comma :: .word "void" :: .decimal 0 :: .rp :: .semi :: ts =>
    some (.nullish,ts)
  | _ => none

def assertion (obj prop : String) : Tokens → Option (Lex.Kind × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word o :: .dot :: .word k :: .comma :: v :: ts => do
    guard (obj = o ∧ prop = k)
    return (v,← finish ts)
  | _ => none

def boolean (key : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (x,xs) ← assertion "__re" key ts
  match x with
  | .word "false" => return (false,xs)
  | .word "true" => return (true,xs)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (lines ts)
  let (a,xs) ← argument (ts.map Lex.Token.kind)
  if a.call then
    guard (safe a.pattern && a.flags.all (fun c => [103,105,109].contains c))
    let (.word "RegExp",ys) ← assertion "__instance" "constructor" xs | none
    let (v,[]) ← assertion "__instance" "source" ys | none
    match a,v with
    | .saved s _,.word "__re" => return ⟨a,s,none⟩
    | .converter ..,.text s => return ⟨a,s,none⟩
    | _,_ => none
  else
    let (.text s,ys) ← assertion "__re" "source" xs | none
    let (m,b) ← boolean "multiline" ys
    let (g,c) ← boolean "global" b
    let (i,[]) ← boolean "ignoreCase" c | none
    return ⟨a,s,some (m,g,i)⟩

end JsProof.Test262.RegExpFactoryRendering
