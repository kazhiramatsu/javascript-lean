import Test262RegExpSymbolCallArguments

/-! Each call is followed by at least one actual observation. The
language includes text substitutions and explicit search misses. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)

abbrev lexAll := RegExpArrowScan.lexAll

def goal (out : String) : Reader Test
  | .word "Array" :: .dot :: .word "isArray" :: .lp :: .word n :: .rp ::
    .comma :: .word b :: .rp :: .semi :: ts => do
    guard (n = out)
    return (.array (← boolean b),ts)
  | .word n :: .dot :: .word "length" :: .comma :: .decimal k :: .rp :: .semi :: ts => do
    guard (n = out ∧ k ≤ ArraySearch.limit)
    return (.size k,ts)
  | .word n :: .lb :: .decimal i :: .rb :: .comma :: .text s :: .rp :: .semi :: ts => do
    guard (n = out ∧ i < Arrays.maxLength)
    return (.entry i s,ts)
  | .word n :: .comma :: .word "null" :: .rp :: .semi :: ts => do
    guard (n = out)
    return (.same .null,ts)
  | .word n :: .comma :: .text s :: .rp :: .semi :: ts => do
    guard (n = out)
    return (.same (.text s),ts)
  | .word n :: .comma :: .decimal k :: .rp :: .semi :: ts => do
    guard (n = out ∧ k ≤ ArraySearch.limit)
    return (.same (.number (.ofNat k)),ts)
  | .word n :: .comma :: .sign true :: .decimal 1 :: .rp :: .semi :: ts => do
    guard (n = out)
    return (.same (.number (.ofInt (-1))),ts)
  | _ => none

def checks (out : String) : Nat → Reader (List Test)
  | 0,_ => none
  | k+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: tail => do
    let (first,xs) ← goal out tail
    let (rest,ts) ← checks out k xs
    return (first::rest,ts)
  | _+1,ts => some ([],ts)

def allowedUnit (c : Nat) := RegExpLiveCursor.simple [c] || [36,40,41,42,43,46,63,94,124].contains c

def segment (b : Header) (raw : String) (ts : Tokens) : Option (Row × Tokens) := do
  let x ← RegExpModifier.spelling raw
  guard (x.pattern.all allowedUnit)
  let lit ← RegExpSyntax.literal raw
  let (input,ts) ← args b.kind ts
  let (tests,ts) ← checks b.names.answer 64 ts
  guard (!tests.isEmpty)
  return (⟨lit,input,tests⟩,ts)

def rows (b : Header) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,xs => do
    let ((rx,ans,raw),ts) ← receiver b.kind false xs
    guard (rx = b.names.rx ∧ ans = b.names.answer)
    let (x,tail) ← segment b raw ts
    return x :: (← rows b fuel tail)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (intro,ts) ← introBlock (ts.map Lex.Token.kind)
  let ((rx,ans,raw),ts) ← receiver intro.kind true ts
  let b ← intro.complete rx ans
  let (x,ts) ← segment b raw ts
  return ⟨b,x::(← rows b 32 ts)⟩

end JsProof.Test262.RegExpSymbolCall
