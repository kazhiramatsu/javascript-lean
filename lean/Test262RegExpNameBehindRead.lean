import Test262RegExpNameBehindRun

/-! The supported checks place the primitive or dense array literal
first. A group lookup must be a single identifier and the only call
to getOwnPropertyNames takes the groups object directly. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNameBehind
open Objects
open RegExpDirections (Term)
open RegExpDirectionNames (Rule)
open RegExpNames (Names)
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpDirectional (entries endAssert)

abbrev lexAll := RegExpScan.lexAll

def matching : Reader (Literal × Text)
  | .text s :: .dot :: .word "match" :: .lp :: .word src :: .rp :: t => do
    return ((← literal src,s),t)
  | _ => none

def operand : Reader (Literal × Text × Bool)
  | .word "Object" :: .dot :: .word "getOwnPropertyNames" :: .lp :: .word src ::
      .dot :: .word "exec" :: .lp :: .text s :: .rp :: .dot :: .word "groups" :: .rp :: t =>
    do return ((← literal src,s,true),t)
  | ts => do
    let ((p,s),rest) ← matching ts
    return ((p,s,false),rest)

def expect : Reader Datum
  | .word "undefined" :: t => some (.undef,t)
  | .text s :: t => some (.text s,t)
  | _ => none

def row : Reader Row
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .lb :: t => do
    let (ds,.comma :: t) ← entries t | none
    let ((p,s,keys),rest) ← operand t
    return (⟨p,s,.array keys ds⟩,← endAssert rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "null" :: .comma :: t => do
    let ((p,s),rest) ← matching t
    return (⟨p,s,.access .failed⟩,← endAssert rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: t => do
    let (v,.comma :: t) ← expect t | none
    let ((p,s),.dot :: .word "groups" :: .dot :: .word field :: rest) ← matching t | none
    let label := bytes field
    guard (!label.isEmpty && label.all Char.isAlpha)
    return (⟨p,s,.access (.field (label.map Char.toNat) v)⟩,← endAssert rest)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (r,rest) ← row t
    return r :: (← rows n rest)

def parse (ts : Lex.Tokens) := rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpNameBehind
