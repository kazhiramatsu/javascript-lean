import Test262RegExpTestTrailingRun

/-! The first block can only use literals. The second also has a
fresh local initialized by string addition with repeat. Function,
parameters and local are pairwise distinct. No arbitrary callbacks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTestTrailing
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open RegExpLiveCursor (place Placed placed safe)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open RegExpExecArguments (read Saw saw)
open RegExpExec (lastKey)
open RegExpGreedyTail (Chunk rule)
open RegExpSteps (ops)
open RegExpMatchReject (put written)
open RegExpCursor (Method)
open RegExpContext (inspectExec checked_exec)
open RegExpCore (AnswerId commit commit_iff)
open Objects.RegExpContext (Rule)
open RegExpGreedyTail (dot)

abbrev lexAll := RegExpArrowScan.lexAll

def direct (s : Text) : Option Chunk := do
  let u :: xs := s | none
  let x : Chunk := ⟨u,xs.takeWhile dot,[],0,xs.dropWhile dot⟩
  guard (x.text = s)
  return x

abbrev Local := Option (String × Chunk)

def subject (x : Local) : Reader Chunk
  | .text s :: ts => do return (← direct s,ts)
  | .word n :: .sign false :: .text tail :: ts => do
    let some (v,a) := x | none
    guard (n = v)
    return ({a with tail},ts)
  | .word n :: ts => do
    let some (v,a) := x | none
    guard (n = v)
    return (a,ts)
  | _ => none

def expected (x : Local) : Reader Nat
  | .decimal n :: ts => do guard (n ≤ ArraySearch.limit);return (n,ts)
  | .word n :: .dot :: .word "length" :: ts => do
    let some (v,a) := x | none
    guard (n = v)
    return (a.size,ts)
  | _ => none

def probe (r b : String) (x : Local) : Reader Probe
  | .word lhs :: .dot :: .word "lastIndex" :: .gt :: .decimal 0 :: .semi ::
    .word receiver :: .dot :: .word "test" :: .lp :: ts => do
    let (a,.rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word atRead :: .dot :: .word "lastIndex" :: .comma :: .word flag ::
      .word "?" :: ts) ← subject x ts | none
    guard (lhs = r ∧ receiver = r ∧ atRead = r ∧ flag = b)
    let (yes,.colon :: ts) ← expected x ts | none
    let (no,.rp :: .semi :: ts) ← expected x ts | none
    return (⟨a,yes,no⟩,ts)
  | _ => none

def probes (r b : String) (x : Local) : Nat → Reader (List Probe)
  | _,.word "var" :: ts => some ([],.word "var" :: ts)
  | _,.rc :: ts => some ([],.rc :: ts)
  | 0,_ => none
  | fuel+1,ts => do
    let (a,ts) ← probe r b x ts
    let (as,ts) ← probes r b x fuel ts
    return (a :: as,ts)

def calls (f : String) : Nat → Tokens → Option (List Call)
  | _,[] => some []
  | fuel+1,.word g :: .lp :: .word raw :: .comma :: .word b :: .rp :: .semi :: ts => do
    guard (g = f ∧ (b = "true" ∨ b = "false"))
    let x ← RegExpModifier.spelling raw
    let [c,46,42] := x.pattern | none
    guard (RegExpLiveCursor.simple [c] && x.code.all (fun u => u == 103 || u == 121))
    return ⟨⟨x,false⟩,b == "true"⟩ :: (← calls f fuel ts)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "function" :: .word f :: .lp :: .word r :: .comma :: .word b ::
    .rp :: .lc :: ts := ts.map Lex.Token.kind | none
  guard (safe ["NaN","Infinity","globalThis","$262","print","Test262Error"] f &&
    safe [f] r && safe [f,r] b)
  let (first,.word "var" :: .word n :: .gt :: .text (u :: us) :: .sign false ::
    .text block :: .dot :: .word "repeat" :: .lp :: .decimal count :: .rp :: .semi :: ts)
    ← probes r b none 16 ts | none
  guard (safe [f,r,b] n && !first.isEmpty)
  let a : Chunk := ⟨u,us,block,count,[]⟩
  let (last,.rc :: ts) ← probes r b (some (n,a)) 16 ts | none
  guard (!last.isEmpty)
  return ⟨first,a,last,← calls f 16 ts⟩

end JsProof.Test262.RegExpTestTrailing
