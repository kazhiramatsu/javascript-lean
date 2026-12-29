import Test262IteratorRelayLex

/-! Complete scripts with an explicit handler lookup receiver,
one of two forwarding expressions and an assertion on the log. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorRelay
open JsProof.Test262.Runtime (Tokens)
open Objects.Iteration.Helper (Request)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open IteratorTrap (Names)
open Assignments (ascii)

def handler (ts : Input) : Option (Names × Bool × Input) := do
  let (n,.word "const" :: .word item :: .eq :: t) ← IteratorTrap.handler ts | none
  guard (distinct [item,n.log,n.handler,n.receiver,n.args,n.key])
  let t ← IteratorTrap.reflectCall n t
  let t ← consume [.word "if",.lp,.word "typeof",.word item,.same,.str (ascii "function"),
    .rp,.word "return"] t
  let (relay,t) ←
    if let .lp :: .word "..." :: .word xs :: .rp :: .arrow :: t := t then do
      guard (distinct [xs,n.handler,n.receiver,item])
      let rest ← consume [.word "new",.word "Proxy",.lp,.word item,.dot,.word "apply",.lp,
        .word n.receiver,.comma,.word xs,.rp,.comma,.word n.handler,.rp,.semi] t
      some (true,rest)
    else do
      let rest ← consume [.word item,.dot,.word "bind",.lp,.word n.receiver,.rp,.semi] t
      some (false,rest)
  let tail ← consume [.word "return",.word item,.semi] t
  return (n,relay,← IteratorTrap.handlerEnd tail)

structure Source where
  visible : List String
  id : String
  mode : Mode
  initial : Nat

def plainSource (n : Names) : Reader Source
  | .word "const" :: .word id :: .eq :: ts => do
    let .number v :: t ← consume [.word "new",.word "Proxy",.lp,.lc,.word "next",.colon,
      .lp,.rp,.arrow,.lp,.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon] ts
      | none
    let t ← consume [.rc,.rp,.comma] t
    let (leave,t) ← if let .word "return" :: .colon :: t := t then do
        let tail ← consume [.lp,.word "value",.rp,.arrow,.lp,.lc,.word "done",.colon,
          .word "true",.comma,.word "value",.rc,.rp,.comma] t
        some (true,tail)
      else some (false,t)
    let t ← consume [.rc,.comma,.word n.handler,.rp,.semi] t
    return (⟨[id],id,.bind leave,v⟩,t)
  | _ => none

def classSource (n : Names) : Reader Source
  | .word "class" :: .word cls :: ts => do
    let t ← consume [.word "extends",.word "Iterator",.lc,.lb,.word "Symbol",.dot,
      .word "iterator",.rb,.lp,.rp,.lc,.word "return",.word "this",.semi,.rc] ts
    let .number v :: t ← consume [.word "next",.lp,.rp,.lc,.word "return",.lc,.word "done",
      .colon,.word "false",.comma,.word "value",.colon] t | none
    let .word id :: .eq :: t ← consume [.rc,.semi,.rc,.rc,.word "const"] t | none
    let .word proxy :: .eq :: t ← consume [.word "new",.word cls,.lp,.rp,.semi,.word "const"] t
      | none
    let t ← consume [.word "new",.word "Proxy",.lp,.word id,.comma,.word n.handler,.rp,.semi] t
    return (⟨[id,cls,proxy],proxy,.relay,v⟩,t)
  | _ => none

def statements (w : String) : Nat → Reader (List Request)
  | _+1,.word "assert" :: t => some ([],.word "assert"::t)
  | fuel+1,.word id :: .dot :: .word method :: .lp :: .rp :: .semi :: t => do
    guard (id == w)
    let q ← match method with
      | "next" => some Request.next
      | "return" => some Request.leave
      | _ => none
    let (qs,tail) ← statements w fuel t
    return (q::qs,tail)
  | _,_ => none

def joined (log : String) (ts : Input) : Option Expected := do
  let .str sep :: .rp :: .comma :: .str expected :: t ←
    consume [.word "assert",.dot,.word "sameValue",.lp,.word log,.dot,.word "join",.lp] ts
    | none
  let [] ← PrototypeGlobals.finish t | none
  return .joined sep expected

def decode (ts : Input) : Option Program := do
  let (n,relay,t) ← handler ts
  let (s,t) ← if relay then classSource n t else plainSource n t
  let .word "const" :: .word w :: .eq :: t := t | none
  guard (distinct (w::n.log::n.handler::s.visible))
  let t ← consume [.word "Iterator",.dot,.word "from",.lp,.word s.id,.rp,.semi] t
  let (calls,t) ← statements w 17 t
  if relay then
    guard calls.isEmpty
    return ⟨s.mode,s.initial,calls,← joined n.log t⟩
  return ⟨s.mode,s.initial,calls,.items (← IteratorTrap.comparison n.log t)⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorRelay
