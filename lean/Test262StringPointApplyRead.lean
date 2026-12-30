import Test262StringPointApplyRun
import Test262RegExpUnicodeScan
import Test262StringCodesRead

/-! Each physical line must be either complete trivia or one complete
statement, including its terminator. A missing boundary, split string
or split function body never causes the reader to ignore a suffix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringPointApply
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)
open TypedArrayBrands (Reader Tokens)
open BoxedMethod.Parser (literal)

def endPosition : Reader (Option Datum)
  | .rp :: rest => some (none,rest)
  | ts => do
    let (d,.rp :: rest) ← literal ts | none
    return (some d,rest)

def receiver : Reader Argument
  | .lc :: .text k :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .word "return" :: .text text :: .semi :: .rc :: .rc :: tail => do
    guard (k = Assignments.ascii "toString")
    let closure : StringScripts.Body := ⟨none,.give (.atom (.datum (.text text)))⟩
    return (.object [(Conversion.toStringKey,.method closure)],tail)
  | ts => do
    let (d,tail) ← literal ts
    return (.simple (.atom (.datum d)),tail)

def params : String → Reader Pack
  | "call", .rp :: rest => some (.direct none,rest)
  | "call", .comma :: ts => do
    let (d,.rp :: tail) ← literal ts | none
    return (.direct (some d),tail)
  | "apply", .rp :: rest => some (.omitted,rest)
  | "apply", .comma :: .lb :: .rb :: .rp :: rest => some (.array none,rest)
  | "apply", .comma :: .lb :: ts => do
    let (d,.rb :: .rp :: tail) ← literal ts | none
    return (.array (some d),tail)
  | _,_ => none

def call : Reader Call
  | .text s :: .dot :: .word "codePointAt" :: .lp :: ts => do
    let (index,tail) ← endPosition ts
    return (.member s index,tail)
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word "codePointAt" ::
      .dot :: .word name :: .lp :: ts => do
    let (arg,tail) ← receiver ts
    let (pack,rest) ← params name tail
    return (.borrowed arg pack,rest)
  | _ => none

def expectation : Tokens → Option Datum
  | .comma :: ts => do
    let (d,[.rp,.semi]) ← literal ts | none
    return d
  | _ => none

def same : Tokens → Option Item
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word "codePointAt" ::
    .dot :: .word "length" :: ts => return .arity (← expectation ts)
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word "propertyIsEnumerable" ::
    .lp :: .text name :: .rp :: ts => do
    guard (name = Assignments.ascii "codePointAt")
    return .enumerable (← expectation ts)
  | ts => do
    let (c,tail) ← call ts
    return .same c (← expectation tail)

def statement : Tokens → Option Item
  | [] => some .trivia
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" ::
    .comma :: .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (c,[.semi,.rc,.rp,.semi]) ← call ts | none
    return .throws c
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (.borrowed (.simple (.atom (.datum .undef))) (.direct none),
        [.semi,.rc,.comma,.word "TypeError",.rp,.semi]) ← call ts | none
    return .discard
  | _ => none

def line (s : String) : Option Item := do
  guard (!(bytes s).contains '\n')
  let ts ← RegExpUnicodeScan.initial s.utf8ByteSize s
  guard (StringCodes.restricted ts)
  statement (ts.map Lex.Token.kind)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

def candidate (s : String) := do
  let xs ← chunks s
  return check (xs.toList.map Prod.snd)

end JsProof.Test262.StringPointApply
