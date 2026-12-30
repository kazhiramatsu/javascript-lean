import Test262IntlDurationClockLex

/-!
The position of the declaration controls which binding and loop form is admitted. Read every key, suffix, field value and assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationClock
open Values Objects


open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (Reader take)
namespace Read

def literal : Reader Operand
  | ⟨.number n,_⟩::t => some (.decimal n,t)
  | t => do return (.safe,← take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] t)

def fields : Nat → Reader Fields
  | _,⟨.rc,_⟩::t => some ([],t)
  | n+1,⟨.word name,_⟩::⟨.colon,_⟩::t => do
    let k ← Intl.Duration.Styles.ordered.find? (fun k => k.name == name)
    let (v,t) ← literal t
    match t with
    | ⟨.rc,_⟩::ts => return ([(k,v)],ts)
    | ⟨.comma,_⟩::ts =>
      let (tail,rest) ← fields n ts
      guard (!tail.any (fun f => f.1 == k))
      return ((k,v)::tail,rest)
    | _ => none
  | _,_ => none

def array : Nat → Reader (List Fields)
  | _,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.lc,_⟩::t => do
    let (vs,t) ← fields 10 t
    guard (!vs.isEmpty)
    let t ← take [.comma] t
    let (tail,rest) ← array n t
    return (vs::tail,rest)
  | _,_ => none

def entries (ts : Tokens) : Option (List Fields × Tokens) := do
  let t ← take [.word "const",.word "durations",.eq,.lb] ts
  let (xs,t) ← array 24 t
  guard (!xs.isEmpty)
  return (xs,← take [.semi] t)

def head : List Lexeme :=
  [.word "const",.word "df",.eq,.word "new",.word "Intl",.dot,.word "DurationFormat",
    .lp,.str (ascii "en"),.comma,.lc]

def clock (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take (head ++ [.word "hours",.colon,.str (ascii "numeric"),.comma]) ts
  let autoSetting := take [.word "minutesDisplay",.colon,.str (ascii "auto"),.comma,
    .word "secondsDisplay",.colon,.str (ascii "auto"),.comma] t
  let t := autoSetting.getD t
  let fraction := take [.word "fractionalDigits",.colon,.number 0,.comma] t
  let t ← take [.rc,.rp,.semi] (fraction.getD t)
  let (xs,t) ← entries t
  return (⟨.hour autoSetting.isSome fraction.isSome,xs⟩,t)

def exactInput (ts : Tokens) : Option (Program × Tokens) := do
  let (xs,t) ← entries ts
  let t ← take (head ++ [.word "style",.colon,.str (ascii "digital"),.rc,.rp,.semi]) t
  return (⟨.precise,xs⟩,t)

def assertions (name : String) : List Lexeme :=
  [.word "for",.lp,.word name,.word "duration",.word "of",.word "durations",.rp,.lc,
    .word name,.word "expected",.eq,.word "formatDurationFormatPattern",.lp,.word "df",.comma,
    .word "duration",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "df",.dot,
    .word "format",.lp,.word "duration",.rp,.comma,.word "expected",.comma,
    .word "#duration",.rp,.semi,.rc]

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.clock ts <|> Read.exactInput ts
  let binding := match p.config with | .precise => "let" | _ => "const"
  let [] ← take (Read.assertions binding) t | none
  return p
end JsProof.Test262.IntlDurationClock
