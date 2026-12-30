import Test262RegExpDirectionalRun
import Test262RegExpScan

/-! Strictly closed calls with literal receivers and literal subjects.
The optional message is an inert string. Any unused tokens, malformed
ranges, repeated flags and out-of-bounds references reject the Script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

namespace JsProof.Test262.RegExpDirectional
open Objects
open Objects.RegExpDirections (Term Rule Dir)
open Values (Text Datum)

open TypedArrayBrands (Tokens Reader)

def entries : Reader (List Datum)
  | .rb::t => some ([],t)
  | .text s::.rb::t => some ([.text s],t)
  | .word "undefined"::.rb::t => some ([.undef],t)
  | .text s::.comma::t => do
    let (ds,rest) ← entries t
    return (.text s::ds,rest)
  | .word "undefined"::.comma::t => do
    let (ds,rest) ← entries t
    return (.undef::ds,rest)
  | _ => none

def endAssert : Tokens → Option Tokens
  | .rp::.semi::t | .comma::.text _::.rp::.semi::t => some t
  | _ => none

def operands : Reader (Method × Literal × Text)
  | .text s::.dot::.word "match"::.lp::.word src::.rp::.comma::t => do
    return ((.matching,← literal src,s),t)
  | .word src::.dot::.word "exec"::.lp::.text s::.rp::.comma::t => do
    return ((.exec,← literal src,s),t)
  | _ => none

def row : Reader Row
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let ((m,p,s),.lb::t) ← operands t | none
    let (ds,rest) ← entries t
    return (⟨m,p,s,.array ds⟩,← endAssert rest)
  | .word "assert"::.dot::.word "sameValue"::.lp::t => do
    let ((m,p,s),.word "null"::t) ← operands t | none
    return (⟨m,p,s,.null⟩,← endAssert t)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (r,rest) ← row t
    return r :: (← rows fuel rest)

def parse (ts : Lex.Tokens) := rows ts.length (ts.map Lex.Token.kind)
abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpDirectional
