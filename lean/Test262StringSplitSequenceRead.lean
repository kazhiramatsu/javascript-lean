import Test262StringSplitSequenceInspect
import Test262RegExpDelimiterScan
import Test262RegExpArrowScan

/-! The two callbacks close over the same var binding. Every regexp
token is re-split at its actual delimiter, including escaped slashes
and slashes inside a class. Flags and dynamic patterns are excluded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)
abbrev lexAll := RegExpDelimiterScan.lexAll

namespace Parser

def distinct : List String → Bool
  | [] => true
  | x :: xs => Realm.scriptIdentifier x && !xs.contains x && distinct xs

def callback (method log : String) : Reader (String × Text × Lex.Kind)
  | .word "var" :: .word name :: .gt :: .lc :: .word f :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: .word ref :: .word "+=" :: .text s ::
    .semi :: .word "return" :: k :: .semi :: .rc :: .rc :: .semi :: xs => do
    guard (method = f ∧ ref = log)
    return ((name,s,k),xs)
  | _ => none

def items (rev : List Datum) : Nat → Reader (List Datum)
  | _,.rb :: rest => some (rev.reverse,rest)
  | n+1,.text s :: .comma :: tail => items (.text s :: rev) n tail
  | n+1,.word "undefined" :: .comma :: tail => items (.undef :: rev) n tail
  | _+1,.text s :: .rb :: rest => some ((.text s :: rev).reverse,rest)
  | _+1,.word "undefined" :: .rb :: rest => some ((.undef :: rev).reverse,rest)
  | _,_ => none

def array : Reader (List Datum)
  | .lb :: ts => do
    let (want,.rp :: .semi :: rest) ← items [] 64 ts | none
    return (want,rest)
  | _ => none

def observation (log result : String) : Reader (Text × List Datum)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .comma :: .text s ::
    .rp :: .semi :: .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word y ::
    .comma :: ts => do
    guard (x = log ∧ y = result)
    let (want,tail) ← array ts
    return ((s,want),tail)
  | _ => none

def call : Reader (String × Text × String × String)
  | .word "var" :: .word name :: .gt :: .text s :: .dot :: .word "split" :: .lp ::
    .word a :: .comma :: .word b :: .rp :: .semi :: rest =>
    some ((name,s,a,b),rest)
  | _ => none

def lead : Reader Head
  | .word "var" :: .word log :: .gt :: .text seed :: .semi :: ts => do
    let ((a,note,.text delimiter),ts) ← callback "toString" log ts | none
    let ((b,mark,.decimal limit),ts) ← callback "valueOf" log ts | none
    let ((result,subject,x,y),ts) ← call ts
    guard (x = a ∧ y = b ∧ limit < 4294967296)
    let ((observed,want),ts) ← observation log result ts
    let p : Head := ⟨log,seed,a,note,delimiter,b,mark,limit,result,subject,observed,want⟩
    guard (distinct p.names)
    return (p,ts)
  | _ => none

def pattern (s : String) : Option Text := do
  let '/' :: cs := bytes s | none
  let (p,[]) ← RegExpDelimiterScan.splitBody cs | none
  return p.map Char.toNat

def optionalLimit : Reader (Option Nat)
  | .rp :: .comma :: ts => some (none,ts)
  | .comma :: .decimal n :: .rp :: .comma :: ts => do
    guard (n < 4294967296)
    return (some n,ts)
  | _ => none

def row : Reader Row
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .text s ::
    .dot :: .word "split" :: .lp :: .word separator :: ts => do
    let source ← pattern separator
    let (cap,ts) ← optionalLimit ts
    let (want,ts) ← array ts
    return (⟨s,source,cap,want⟩,ts)
  | _ => none

def rows : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (item,rest) ← row ts
    return item :: (← rows n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (p,tail) ← Parser.lead (ts.map Lex.Token.kind)
  return ⟨p,← Parser.rows 32 tail⟩

end JsProof.Test262.StringSplitSequence
