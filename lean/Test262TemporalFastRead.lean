import Test262TemporalFastArguments

/-!
Accept a single Temporal call site per file. Match both operand orders,
tie every result to its assertion and preserve the lexical boundary of each
callback. Optional messages are literal strings.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)
open TemporalLex (word take family string arrow Reader endTest)
open TemporalInvalid (Fixture)

namespace Parser

def letResult := take [.word "const",.word "result",.eq]

def direct (c : Callback) (ts : Tokens) : Option (Site × Trial × Tokens) := do
  let (f,t) ← family (← letResult ts)
  if let some t := take [.dot,.word "from",.lp,.word c.param,.rp,.semi] t then
    let (obs,t) ← answer t
    return (⟨f,.fromString⟩,⟨c.helper,.copy,obs⟩,t)
  let t ← take [.dot,.word "compare",.lp] t
  let (x,t) ← name t
  let (y,t) ← name (← take [.comma] t)
  guard (x ≠ y ∧ (x = c.param ∨ y = c.param))
  let (obs,t) ← answer (← take [.rp,.semi] t)
  let left := x == c.param
  return (⟨f,.compare⟩,⟨c.helper,.compare left (if left then y else x),obs⟩,t)

def member (xs : Scope) (c : Callback) (ts : Tokens) : Option (Site × Trial × Tokens) := do
  let (ref,t) ← localReceiver xs c ts
  let recv := Task.member ref.input
  if let some t := take [.word "assert",.lp,.word ref.name,.dot,.word "equals",.lp,
      .word c.param,.rp,.rp,.semi] t then
    return (⟨ref.input.family,.equals⟩,⟨c.helper,recv,.standard (.equality true) none⟩,t)
  let (m,t) ← word (← take [.word ref.name,.dot] (← letResult t))
  guard (m = "since" ∨ m = "until")
  let (obs,t) ← total (← take [.lp,.word c.param,.rp,.semi] t)
  return (⟨ref.input.family,if m = "since" then .since else .until⟩,⟨c.helper,recv,obs⟩,t)

def readTrial (xs : Scope) (ts : Tokens) : Option (Site × Trial × Tokens) := do
  let (c,t) ← head xs ts
  let (s,op,t) ← direct c t <|> member xs c t
  return (s,op,← endTest (← take [.rc] t))

def more (xs : Scope) (site : Site) : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (s,c,t) ← readTrial xs ts
    guard (s.family = site.family ∧ s.op = site.op)
    return c :: (← more xs site fuel t)

def read (ts : Tokens) : Option Program := do
  let (xs,t) ← outer 4 [] ts
  let (s,c,t) ← readTrial xs t
  return ⟨s,xs,c :: (← more xs s 6 t)⟩

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalFast
