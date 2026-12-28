import Test262RegExpInvalidControlScan

/-! The generator binds one counter per filtered loop or reuses
the var counter introduced by its two unfiltered loops. The filter
must be a flag-free literal. Source-level line restrictions are
applied after joining the token streams, including across a cut. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpInvalidControl.Parser
open TypedArrayBrands (Tokens Reader)
open Values (Text)

def names (used : List String) :=
  RegExpIdentity.Parser.localName ("letter" :: "source" :: "String" :: "Test262Error" :: used)

def kinds (restricted close : Bool) : Lex.Tokens → Option Tokens
  | [] => some []
  | t :: ts => do
    guard (!(restricted && t.line) && RegExpExecArguments.Parser.permitted t)
    let tight := match t.kind with
      | .word "yield" | .word "throw" => true
      | _ => false
    let paren := match t.kind with | .rp => true | _ => false
    let tail ← kinds tight paren ts
    if let .word "if" := t.kind then
      if close && t.line then return .semi :: t.kind :: tail
    return t.kind :: tail

theorem line_break (close : Bool) (pos : Nat) (k : Lex.Kind) (ts : Lex.Tokens) :
    kinds true close (⟨k,pos,true⟩::ts) = none := by rw [kinds];rfl

def header (x : String) : Reader Range
  | .gt :: .decimal lo :: .semi :: .word i :: .word "<=" :: .decimal hi ::
      .semi :: .word n :: .question :: .rp :: .lc :: ts => do
    guard (i = x ∧ n = x)
    return (⟨lo,hi⟩,ts)
  | _ => none

def unit (x : String) : Tokens → Option Tokens
  | .word "String" :: .dot :: .word "fromCharCode" :: .lp :: .word n :: .rp ::
      .semi :: ts => if n = x then some ts else none
  | _ => none

def unfiltered (x : String) (ts : Tokens) : Option (Range × Tokens) := do
  let (w,.word "yield" :: tail) ← header x ts | none
  let .rc :: .word "for" :: .lp :: .word i :: rest ← unit x tail | none
  guard (i = x)
  return (w,rest)

def ranges (g : String) : Reader (String × List Range)
  | .word "for" :: .lp :: .word "var" :: .word i :: ts => do
    guard (names [g] i)
    let (a,ts) ← unfiltered i ts
    let (b,ts) ← unfiltered i ts
    return ((i,[a,b]),ts)
  | .word "for" :: .lp :: .word "let" :: .word i :: ts => do
    guard (names [g] i)
    return ((i,[]),ts)
  | _ => none

def filtered : Reader Text
  | .word "if" :: .lp :: .bang :: .word "letter" :: .dot :: .word "match" :: .lp ::
      .word raw :: .rp :: .rp :: .lc :: .word "yield" :: .word "letter" :: .semi ::
      .rc :: .rc :: .word "yield" :: .text [] :: .semi :: .rc :: ts => do
    let '/' :: cs := bytes raw | none
    return (cs.map Char.toNat,ts)
  | _ => none

structure Producer where
  name : String
  before : List Range
  range : Range
  filter : Text

def producer : Reader Producer
  | .word "function" :: .word "*" :: .word g :: .lp :: .rp :: .lc :: ts => do
    guard (names [] g)
    let ((i,seq),ts) ← ranges g ts
    let (w,.word "let" :: .word "letter" :: .gt :: ts) ← header i ts | none
    let (pat,ts) ← filtered (← unit i ts)
    return (⟨g,seq,w,pat⟩,ts)
  | _ => none

end JsProof.Test262.RegExpInvalidControl.Parser
