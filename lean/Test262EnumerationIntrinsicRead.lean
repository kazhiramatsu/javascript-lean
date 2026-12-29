import Test262EnumerationIntrinsicTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.EnumerationIntrinsic
open BoundInvocation (Reader Input)
open PrototypeGuards (consume lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def origin : Reader Origin
  | .word "this" :: .semi :: ts => some (.top,ts)
  | .word "Function" :: .lp :: .str s :: .rp :: .lp :: .rp :: .semi :: ts =>
    some (.dynamic s,ts)
  | _ => none

def transfers (alias : String) : Nat → Reader (List Method)
  | _, .word "var" :: ts => some ([],ts)
  | n+1, .word name :: .dot :: .word key :: .eq :: .word "Object" :: .dot ::
    .word source :: .semi :: ts => do
    guard (name == alias && key == source)
    let m ← method key
    let (ms,t) ← transfers alias n ts
    return (m::ms,t)
  | _,_ => none

def swap (alias : String) (msg : Values.Text) (ts : Input) : Option Program := do
  let (ms,.word global :: .eq :: next) ← transfers alias ts.length ts | none
  guard (BoundInvocation.distinct [alias,global])
  let (via,tail) ← origin next
  let ready ← consume [.word global,.dot,.word "Object",.eq,.word alias,.semi] tail
  let checked ← consume [.word "Object",.comma,.word alias] (← assertion ready)
  count msg (.object via ms) (← finish checked)

def replace (alias : String) (msg : Values.Text) (name : String) (ts : Input) : Option Program := do
  let m ← method name
  let ready ← consume [.eq,.word alias,.semi] ts
  let checked ← consume [.word "Object",.dot,.word name,.comma,.word alias] (← assertion ready)
  count msg (.method m) (← finish checked)

def decode : Input → Option Program
  | .word "var" :: .word name :: .eq :: .lc :: ts => abrupt name ts
  | .word "function" :: .word alias :: .lp :: .rp :: ts => do
    guard (BoundInvocation.identifier alias)
    let (b,next) ← raises ts
    guard (b.error == .test)
    match next with
    | .word "Object" :: .dot :: .word x :: more => replace alias b.message x more
    | _ => swap alias b.message next
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.EnumerationIntrinsic
