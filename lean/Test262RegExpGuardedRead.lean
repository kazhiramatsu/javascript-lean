import Test262RegExpGuardedRun
import Test262RegExpScan

/-! Full token consumption. The slot, method names, primitive + operand,
expected completion and empty catch are checked at each occurrence. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpExec (execKey lastKey)
open RegExpDisplay (Original Render)
open Objects.RegExpContext.Entry (dispatch)
open StringMatchIterator (builtinExec)
open RegExpRecompile (scope ports readsFlags)
open PrimitiveHome (key)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpScan.lexAll

def expected : Reader (List Datum)
  | .text s :: .rb :: ts => some ([.text s],ts)
  | .text s :: .comma :: ts => do
    let (xs,rest) ← expected ts
    return (.text s :: xs,rest)
  | _ => none

def compareCall (ts : Tokens) : Option (Item × Tokens) := do
  let (a,.comma :: .word raw :: .dot :: .word "exec" :: .lp ::
    .text s :: .rp :: .rp :: .semi :: rest) ← expected ts | none
  let other : Option String ← if raw = "gcgcz" then some none else do
    let _ ← body raw
    some (some raw)
  return (.compare ⟨a,other,s⟩,rest)

def operation : Reader Probe
  | .word raw :: .dot :: .word "test" :: .lp :: .text s :: .rp ::
    .comma :: .word "false" :: ts => do return (← tested raw s,ts)
  | .text s :: .dot :: .word "match" :: .lp :: .word raw :: .rp ::
    .comma :: .word "null" :: ts => do return (← direct raw s,ts)
  | .text s :: .dot :: .word "match" :: .lp :: .word raw :: .sign false :: .text [] ::
    .rp :: .comma :: .word "null" :: ts => do return (← printed raw s,ts)
  | _ => none

def item : Reader Item
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .lb :: ts => compareCall ts
  | .word "try" :: .lc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (p,.rp :: .semi :: .rc :: .word "catch" :: .lp :: .word "e" :: .rp ::
      .lc :: .rc :: rest) ← operation ts | none
    return (.probe p,rest)
  | _ => none

def many : Nat → Tokens → Option (List Item)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (x,tail) ← item ts
    return x :: (← many n tail)

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word "gcgcz" :: .gt :: .word raw :: .semi :: rows :=
    ts.map Lex.Token.kind | none
  let _ ← body raw
  let xs ← many rows.length rows
  guard (!xs.isEmpty)
  return ⟨raw,xs⟩

end JsProof.Test262.RegExpGuarded
