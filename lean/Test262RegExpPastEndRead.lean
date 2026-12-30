import Test262RegExpPastEndScan
import Test262RegExpPastEndRun

/-! Bind the three receivers throughout declaration, assignments and
observations. Capture every string piece, even the diagnostic arguments
used only on an assertion error. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpPastEndScan.lexAll

def beginArray : Reader Text
  | .word "var" :: .word "R_g" :: .gt :: .word "/./g" :: .comma ::
    .word "R_y" :: .gt :: .word "/./y" :: .comma ::
    .word "R_gy" :: .gt :: .word "/./gy" :: .semi ::
    .word "var" :: .word "S" :: .gt :: .text s :: .semi ::
    .word "var" :: .word "lastIndex" :: .semi ::
    .word "var" :: .word "bigLastIndexes" :: .gt :: .lb :: ts => some (s,ts)
  | _ => none

def term : Reader Term
  | .decimal 2 :: .word "**" :: .decimal 32 :: ts => some (.power,ts)
  | .word "Number" :: .dot :: .word "MAX_VALUE" :: ts => some (.maximum,ts)
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: ts => some (.safe,ts)
  | .word "Infinity" :: ts => some (.infinity,ts)
  | .decimal n :: ts => some (.literal n,ts)
  | _ => none

def indices : Nat → Reader (List Index)
  | 0,_ => none
  | fuel+1,ts => do
    let (t,ts) ← term ts
    let (delta,ts) := match ts with
      | .sign b :: .decimal x :: tail => (some (b,x),tail)
      | _ => (none,ts)
    match ts with
    | .rb :: .semi :: rest => return ([⟨t,delta⟩],rest)
    | .comma :: tail =>
      let (es,tail) ← indices fuel tail
      return (⟨t,delta⟩ :: es,tail)
    | _ => none

def enter : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "var" :: .word "i" :: .gt :: .decimal 0 :: .semi ::
    .word "i" :: .word "<" :: .word "bigLastIndexes" :: .dot :: .word "length" ::
    .semi :: .word "i" :: .word "++" :: .rp :: .lc ::
    .word "lastIndex" :: .gt :: .word "bigLastIndexes" :: .lb :: .word "i" :: .rb ::
    .semi :: ts => some ts
  | _ => none

def assignment (expected : String) : Tokens → Option Tokens
  | .word receiver :: .dot :: .word "lastIndex" :: .gt :: .word "lastIndex" :: .semi ::
    ts => if receiver = expected then some ts else none
  | _ => none

def test (expected : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word receiver ::
    .dot :: ts => if receiver = expected then some ts else none
  | _ => none

def failure (name : String) (ts : Tokens) : Option (Pair × Tokens) := do
  let .word "exec" :: .lp :: .word "S" :: .rp :: .comma :: .word "null" :: .comma ::
    .text a :: .sign false :: .word "S" :: .sign false :: .text b ::
    .sign false :: .word "lastIndex" :: .rp :: .semi :: rest ← test name ts | none
  return (⟨a,b⟩,rest)

def cursor (name : String) (ts : Tokens) : Option (Pair × Tokens) := do
  let .word "lastIndex" :: .comma :: .decimal 0 :: .comma :: .text a ::
    .sign false :: .word "lastIndex" :: .sign false :: .text b ::
    .rp :: .semi :: rest ← test name ts | none
  return (⟨a,b⟩,rest)

def triple (read : String → Reader Pair) (ts : Tokens) : Option (List Pair × Tokens) := do
  let (x,ts) ← read "R_g" ts
  let (y,ts) ← read "R_y" ts
  let (z,ts) ← read "R_gy" ts
  return ([x,y,z],ts)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpPastEndScan.allowed ts)
  let (s,ts) ← beginArray (ts.map Lex.Token.kind)
  let (terms,ts) ← indices ts.length ts
  let ts ← assignment "R_g" (← enter ts)
  let ts ← assignment "R_gy" (← assignment "R_y" ts)
  let (first,ts) ← triple failure ts
  let (last,[.rc]) ← triple cursor ts | none
  return ⟨⟨s,first,last⟩,terms⟩

end JsProof.Test262.RegExpPastEnd
