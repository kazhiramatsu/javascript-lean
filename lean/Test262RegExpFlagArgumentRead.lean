import Test262RegExpFlagArgumentRun
import Test262RegExpArrowScan

/-! Flags may be omitted, undefined, null or a primitive string.
A literal must independently pass the matcher parser. Unknown flags
are never treated as a SyntaxError based on a parser failure. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagArgument
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (resolve Resolved Lookup resolved)
open RegExpRecompile (Machine initial runtime allocate allocated Allocated method ports
  original codes ReadsFlags readsFlags)
open Objects.RegExpRecompile (Compiled compile compiled_iff Exit)
open RegExpSetSite (Literal)
open RegExpInstantiate (dispatch Dispatched dispatched)
open RegExpRecompile.Parser (literal)

abbrev lexAll := RegExpArrowScan.lexAll

def flags : Reader Datum
  | .rp :: ts | .comma :: .word "undefined" :: .rp :: ts => some (.undef,ts)
  | .comma :: .text f :: .rp :: ts => some (.text f,ts)
  | .comma :: .word "null" :: .rp :: ts => some (.null,ts)
  | _ => none

def pattern : Reader Pattern
  | .text s :: ts => some (.text s,ts)
  | .word raw :: ts => do return (.literal (← literal raw),ts)
  | _ => none

def action : Reader Action
  | .word "RegExp" :: .lp :: .word raw :: ts => do
    return (.copy (← literal raw) false,ts)
  | .word "new" :: .word "RegExp" :: .lp :: .word raw :: ts => do
    return (.copy (← literal raw) true,ts)
  | .word raw :: .dot :: .word "compile" :: .lp :: ts => do
    let (p,tail) ← pattern ts
    return (.change (← literal raw) p,tail)
  | _ => none

def error : String → Option Expected
  | "TypeError" => some .typeError
  | "SyntaxError" => some .syntaxError
  | _ => none

def statement : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (a,rest) ← action ts
    let (f,.dot :: .word "flags" :: .comma :: .text x :: .rp :: .semi :: ts) ← flags rest | none
    return (⟨a,f,.flags x⟩,ts)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word n :: .comma ::
    .lp :: .rp :: .word "=>" :: ts => do
    let (a,rest) ← action ts
    let (f,.rp :: .semi :: ts) ← flags rest | none
    return (⟨a,f,← error n⟩,ts)
  | _ => none

def statements : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (s,ts) ← statement ts
    return s :: (← statements fuel ts)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts && !ts.isEmpty)
  statements 64 (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpFlagArgument
