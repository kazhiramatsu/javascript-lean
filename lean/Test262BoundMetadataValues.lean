import Test262BoundMetadataRun
import Test262Decimal

/-! Literal values and the descriptor forms accepted by the bind
profile. The shared lexer produces one token per complete
fraction. Tokens separated by trivia never form a single number. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BoundMetadata
open Values (Text Datum Number)
open DescriptorScripts.Parser (Tokens Reader)

abbrev lexAll := SearchScripts.lexAll

def intact : Lex.Tokens → Bool
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => intact ts
  | [] => true

def localName (x : String) :=
  DescriptorScripts.localName x && x != "arguments" && x != "eval"

def keyName : String → Option Slot
  | "length" => some .length
  | "name" => some .name
  | _ => none

def keyText (s : Text) : Option Slot :=
  if s == Assignments.ascii "name" then some .name
  else if s == Assignments.ascii "length" then some .length
  else none

def unsigned (negative : Bool) : Reader Number
  | .fraction coefficient exp10 :: rest => do
    return (← Decimal.ofParts negative coefficient exp10,rest)
  | .decimal m :: rest => do
    guard (m < 10^20)
    let n := Number.ofNat m
    return (if negative then n.negate else n,rest)
  | .word "NaN" :: rest => some (.nan,rest)
  | .word "Infinity" :: rest => some (if negative then .negInfinity else .posInfinity,rest)
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: rest =>
    let n := Number.ofNat 9007199254740991
    some (if negative then n.negate else n,rest)
  | _ => none

def number : Reader Number
  | .sign true :: rest => unsigned true rest
  | rest => unsigned false rest

def primitive : Reader Datum
  | .word "undefined" :: ts => some (.undef,ts)
  | .word "null" :: ts => some (.null,ts)
  | .word "true" :: ts => some (.flag true,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .text s :: ts => some (.text s,ts)
  | ts => do
    let (n,rest) ← number ts
    return (.number n,rest)

def sourceValue : Reader SourceValue
  | .word "Symbol" :: .lp :: .text _ :: .rp :: ts
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol,ts)
  | .word "new" :: .word "Number" :: .lp :: ts => do
    let (n,.rp :: rest) ← number ts | none
    return (.box n,rest)
  | .lc :: .rc :: ts => some (.emptyObject,ts)
  | ts => do
    let (v,rest) ← primitive ts
    return (.literal v,rest)

def field : Reader SourceValue
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
    .rp :: .semi :: .rc :: ts => some (.getter,ts)
  | .word "value" :: .colon :: ts => sourceValue ts
  | _ => none

def replacement : Reader (Slot × SourceValue)
  | .comma :: .text prop :: .comma :: .lc :: ts => do
    let key ← keyText prop
    let (v,.rc :: .rp :: .semi :: rest) ← field ts | none
    return ((key,v),rest)
  | _ => none

def finish : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: ts
  | .rp :: .semi :: ts => some ts
  | _ => none

end JsProof.Test262.BoundMetadata
