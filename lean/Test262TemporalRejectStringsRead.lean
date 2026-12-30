import Test262TemporalRejectStringsSyntax

/-!
Read the whole script, including fixture order, the complete array,
the callback and both invocations in comparison loops. A line
terminator before an arrow or an unbound diagnostic fails closed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectStrings
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)

def declaration (ts : Tokens) : Option (Fixture × Tokens) := do
  let (x,t) ← word (← take [.word "const"] ts)
  guard (x = "other" ∨ x = "epoch" ∨ x = "instance")
  let (v,t) ← TemporalConstruct.construct (← take [.eq] t)
  return (⟨x,v⟩,← take [.semi] t)

def beginCall (ts : Tokens) := do
  let (false,t) ← TemporalInvalid.Read.beginAssert ts | none
  return t

/-- The diagnostic is evaluated outside the callback. Interpolation must
use the loop variable and may only convert an already bound string. -/
def label (callback : Bool) (ts : Tokens) : Option Tokens := do
  if let some rest := TemporalLex.endTest ts then return rest
  let (value,t) ← word (← take [.comma] ts)
  if callback then
    guard (value = TemporalInfinity.mark "invalid date-time string (${s})")
  else
    let tag := bytes (TemporalInfinity.mark "")
    guard ((bytes value).take tag.length = tag)
    let (n,[]) ← TemporalInvalid.diagnostic 0 (((bytes value).drop tag.length) ++ ['`']) | none
    guard (n ≤ 1)
  take [.rp,.semi] t

def each (rows : List Row) (ts : Tokens) : Option Program := do
  let t ← TemporalInfinity.Parser.each "s" (← take [.word "invalidStrings"] ts)
  let (f,t) ← family (← beginCall t)
  let t ← take [.dot,.word "from",.lp,.word "s",.rp] t
  let [] ← TemporalInfinity.Parser.done (← label true t) | none
  return ⟨⟨⟨f,.fromString⟩,none,false,false,rows,[.direct]⟩,true⟩

def loop (rows : List Row) (ts : Tokens) : Option Program := do
  let b := declaration ts
  let t := (b.map Prod.snd).getD ts
  let fixture := b.map Prod.fst
  let t ← take [.word "for",.lp,.word "const",.word "arg",.word "of",
    .word "invalidStrings",.rp,.lc] t
  let (s,a,t) ← TemporalInvalid.Read.site fixture (← beginCall t)
  let t ← label false t
  let (attempts,t) ← match a with
    | .compare _ _ => do
      let (f,t) ← family (← beginCall t)
      guard (f = s.family)
      let (next,t) ← TemporalInvalid.Read.compare fixture (← take [.dot,.word "compare",.lp] t)
      pure ([a,next],← label false t)
    | _ => some ([a],t)
  let [] ← take [.rc] t | none
  return ⟨⟨s,fixture,false,false,rows,attempts⟩,false⟩

def parse (ts : Tokens) : Option Program := do
  let (rows,t) ← TemporalInvalid.Read.rows 80 (← take [.word "const",.word "invalidStrings",.eq,.lb] ts)
  each rows t <|> loop rows t

end JsProof.Test262.TemporalRejectStrings
