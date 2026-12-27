import Test262TemporalInvalidSyntax

/-!
Read literal arrays and the single optional, closed fixture declaration.
A reference to timeZone is allowed only after its exact UTC binding and
only in the second constructor position. Check the arrow line boundary,
the complete callback parameter and all diagnostic substitutions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid.Read
open Objects Objects.Temporal Values
open TemporalLex (take arrow family word string Reader)
open GeneratorMeta (ascii)

def decl (ts : Tokens) : Option Tokens :=
  take [.word "const"] ts <|> take [.word "var"] ts

def fixture (ts : Tokens) : Option (Fixture × Tokens) := do
  let zone := take [.word "const",.word "timeZone",.eq,.str (ascii "UTC"),.semi] ts
  let (x,t) ← word (← decl (zone.getD ts))
  guard (["instance","time","datetime","epoch","ok","plainDate","dateTime","plainTime","yearMonth"].contains x)
  let t ← take [.eq] t
  if zone.isSome then
    let (f,t) ← family (← take [.word "new"] t)
    guard (f = .zonedDateTime)
    let (.big n,t) ← TemporalConstruct.literal (← take [.lp] t) | none
    let t ← take [.comma,.word "timeZone",.rp,.semi] t
    return (⟨x,⟨f,[.big n,.text (ascii "UTC")]⟩⟩,t)
  let (input,t) ← TemporalConstruct.construct t
  return (⟨x,input⟩,← take [.semi] t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  if let some t := take [.lb] ts then
    let (x,t) ← string t
    let (y,t) ← string (← take [.comma] t)
    return (⟨x,some y⟩,← take [.rb] t)
  let (x,t) ← string ts
  return (⟨x,none⟩,t)

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← row ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← rows n (← take [.comma] t)
    return (x::xs,t)

def setup (ts : Tokens) : Option (Option Fixture × Bool × List Row × Tokens) := do
  let before := fixture ts
  let t ← decl ((before.map Prod.snd).getD ts)
  let (xs,t) ← rows 65 (← take [.word "invalidStrings",.eq,.lb] t)
  if let some (b,_) := before then return (some b,true,xs,t)
  if let some (b,t) := fixture t then return (some b,false,xs,t)
  return (none,false,xs,t)

def callback (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "invalidStrings",.dot,.word "forEach",.lp] ts
  if let some t := take [.word "function",.lp,.word "arg",.rp,.lc] t then return (false,t)
  let t ← take [.lp] t
  if let some t := take [.lb,.word "arg",.comma,.word "descr",.rb,.rp] t then
    return (true,← take [.lc] (← arrow t))
  return (false,← take [.lc] (← arrow (← take [.word "arg",.rp] t)))

def beginAssert (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma] ts
  if let some t := take [.word "function",.lp,.rp,.lc] t then return (true,t)
  return (false,← arrow (← take [.lp,.rp] t))

def endAssert (block : Bool) (scope : Nat) (ts : Tokens) : Option Tokens := do
  let t ← if block then take [.semi,.rc] ts else some ts
  let t ← message scope (← take [.comma] t)
  take [.rp,.semi] t

def operand (b : Option Fixture) (ts : Tokens) : Option (Operand × Tokens) := do
  if let some (x,t) := TemporalConstruct.construct ts then return (.fresh x,t)
  let some x := b | none
  return (.bound,← take [.word x.name] ts)

def compare (b : Option Fixture) (ts : Tokens) : Option (Attempt × Tokens) := do
  if let some t := take [.word "arg",.comma] ts then
    let (x,t) ← operand b t
    return (.compare true x,← take [.rp] t)
  let (x,t) ← operand b ts
  return (.compare false x,← take [.comma,.word "arg",.rp] t)

def site (b : Option Fixture) (ts : Tokens) : Option (Site × Attempt × Tokens) := do
  if let some (f,t) := family ts then
    if let some t := take [.dot,.word "from",.lp,.word "arg",.rp] t then
      return (⟨f,.fromString⟩,.direct,t)
    let (a,t) ← compare b (← take [.dot,.word "compare",.lp] t)
    return (⟨f,.compare⟩,a,t)
  let some x := b | none
  let (k,t) ← word (← take [.word x.name,.dot] ts)
  let ops : List Op := [.equals,.since,.until,.withPlainTime,.toPlainDateTime,.toZonedDateTime]
  let op ← ops.find? (fun op => op.name == k)
  if op = .toZonedDateTime then
    let t ← take [.lp,.lc,.word "plainTime",.colon,.word "arg",.comma,.word "timeZone",
      .colon,.str (ascii "UTC"),.rc,.rp] t
    return (⟨x.input.family,op⟩,.plainTimeBag,t)
  return (⟨x.input.family,op⟩,.receiver,← take [.lp,.word "arg",.rp] t)

end JsProof.Test262.TemporalInvalid.Read
