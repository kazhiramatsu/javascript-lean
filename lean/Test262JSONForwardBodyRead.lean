import Test262JSONForwardLex

/-! Bind both parameters, the source destructuring and the chosen
list access. Read nested guards and every branch even when a test
can never select it for the current input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONForwardReplace
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JSONForwardEffects (Edit Body Branch)
open Objects (Key)
open Values (Text)

structure Binding where
  item : String
  written : String
  index : String
  keys : String
  outer : List String

def Binding.loop (b : Binding) := !b.item.isEmpty

def target (ts : Input) : Option (Key × Input) := do
  let (k,ts) ← JSONMember.field ts
  guard (k != .string (GeneratorMeta.ascii "__proto__"))
  return (k,ts)

def edit (b : Binding) (value : String) : Reader Edit
  | .word "if" :: ts => do
    guard b.loop
    let ts ← consume [.lp,.word "#not",.word b.written,.rp,.lc,.word "this"] ts
    let (k,ts) ← target ts
    let ts ← consume [.eq,.word b.item,.semi,.word b.written,.eq,.word "true",.semi,.rc] ts
    return (.once k,ts)
  | .word "this" :: ts => do
    let (k,.eq :: .number n :: .semi :: rest) ← target ts | none
    return (.write k n,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma :: ts => do
    let (check,ts) ← match ts with
      | .number n :: rest => do
        guard (name = value)
        pure (Edit.value n,rest)
      | .str text :: rest => do
        guard (name = "source")
        pure (Edit.origin (some text),rest)
      | .word "undefined" :: rest => do
        guard (name = "source")
        pure (Edit.origin none,rest)
      | _ => none
    return (check,← PrototypeGlobals.finish ts)
  | _ => none

def effectList (b : Binding) (value : String) : Nat → Reader (List Edit)
  | 0,_ => none
  | _+1,.rc :: rest => some ([],rest)
  | n+1,ts => do
    let (one,ts) ← edit b value ts
    let (more,ts) ← effectList b value n ts
    return (one::more,ts)

def casesOf (b : Binding) (key value : String) : Nat → Reader (List Branch)
  | 0,_ => none
  | n+1,.word "if" :: .lp :: .word test :: cmp :: .str label :: .rp :: .lc :: ts => do
    guard (test = key)
    let equal ← match cmp with
      | .same => some true
      | .word "#strictNe" => some false
      | _ => none
    let (body,ts) ← effectList b value 65 ts
    let first : Branch := ⟨label,equal,body⟩
    if let .word "else" :: rest := ts then
      let (more,rest) ← casesOf b key value n rest
      return (first::more,rest)
    return ([first],ts)
  | _,_ => none

def callback (b : Binding) : Reader Body
  | .word "function" :: .lp :: .word key :: .comma :: .word value :: ts => do
    guard (BoundInvocation.distinct (key::value::"source"::b.outer))
    let ts ← consume [.comma,.lc,.word "source",.rc,.rp,.lc,.word "assert",.dot,
      .word "sameValue",.lp,.word key,.comma,.word b.keys] ts
    let ts ← if b.loop then consume [.dot,.word "shift",.lp,.rp] ts
      else consume [.lb,.word b.index,.increment,.rb] ts
    let (choices,ts) ← casesOf b key value 65 (← PrototypeGlobals.finish ts)
    let .word "return" :: ts := ts | none
    let ts ← if b.loop then consume [.word "this",.lb,.word key,.rb] ts else consume [.word value] ts
    return (⟨b.loop,choices⟩,← consume [.semi,.rc] ts)
  | _ => none

end JsProof.Test262.JSONForwardReplace
