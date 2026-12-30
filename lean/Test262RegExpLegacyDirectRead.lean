import Test262RegExpLegacyDirectModel
import Test262RegExpLegacyReceiverRead
import Test262RegExpScan

/-! Closed Script grammar for direct calls, Function.prototype.call,
and nested iterations over ordinary dense literals. Retain all closure
parameter names, the actual receiver and operation, and the sequence of
assertions. Diagnostic operands are closed, total, and length bounded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyDirect
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)
open RegExpLegacyBag
open Objects.ArrayCallback.Dense (buffer ops request events executes)
open Objects.FunctionDispatch (ListFrom Invoke)

abbrev Tokens := List Lex.Kind
abbrev lexAll := RegExpScan.lexAll

def allowed : Lex.Token → Bool
  | ⟨.text x,_,_⟩ => decide (x.length ≤ 65536)
  | t => RegExpLegacyReceiver.restricted t

def begin (arg : String) : Tokens → Option Tokens
  | .dot :: .word "forEach" :: .lp :: .word "function" :: .lp :: .word param ::
    .rp :: .lc :: t => do guard (arg = param);return t
  | _ => none

def finish : Tokens → Option Tokens
  | .rc :: .rp :: .semi :: t => some t
  | _ => none

def descriptor : Tokens → Option Tokens
  | .word "const" :: .word "desc" :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .comma ::
    .word "property" :: .rp :: .semi :: t => some t
  | _ => none

def actionsLoop : Tokens → Option Tokens
  | .lb :: .text [103,101,116] :: .comma :: .text [115,101,116] :: .rb :: t => do
    let (.word "const" :: .word "messagePrefix" :: .gt :: .text _ :: .sign false ::
      .word "property" :: .sign false :: .text _ :: .sign false :: .word "accessor" ::
      .sign false :: .text _ :: .semi :: more) ← begin "accessor" t | none
    return more
  | _ => none

def member : Bool → Tokens → Option Tokens
  | false,.word "desc" :: .dot :: .word "get" :: t => some t
  | true,.word "desc" :: .lb :: .word "accessor" :: .rb :: t => some t
  | _,_ => none

def callableSuffix : Bool → Tokens → Option Tokens
  | false,.word "property" :: .sign false :: .text _ :: .rp :: .semi :: t => some t
  | true,.word "messagePrefix" :: .rp :: .semi :: t => some t
  | _,_ => none

def callable (both : Bool) : Tokens → Option (Bool × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: t => do
    let (.comma :: .text expected :: .comma :: rest) ← member both t | none
    return (decide (expected = (bytes "function").map Char.toNat),← callableSuffix both rest)
  | _ => none

inductive Target where
  | descriptor | literal | prototype | current

def callArgs : Target → Tokens → Option Tokens
  | .descriptor,.lp :: .rp :: .semi :: t => some t
  | .literal,.dot :: .word "call" :: .lp :: .word "/ /" :: .rp :: .semi :: t => some t
  | .prototype,.dot :: .word "call" :: .lp :: .word "RegExp" :: .dot ::
    .word "prototype" :: .rp :: .semi :: t => some t
  | .current,.dot :: .word "call" :: .lp :: .word "value" :: .rp :: .semi :: t => some t
  | _,_ => none

def message : Bool → Tokens → Option Tokens
  | false,.text _ :: .sign false :: .word "property" :: .sign false :: .text _ :: t => some t
  | true,.word "messagePrefix" :: .sign false :: .text _ :: t => some t
  | _,_ => none

def close : Target → Tokens → Option Tokens
  | .current,.sign false :: .word "value" :: .sign false :: .text _ :: .rp :: .semi :: t => some t
  | .descriptor,.rp :: .semi :: t | .literal,.rp :: .semi :: t
  | .prototype,.rp :: .semi :: t => some t
  | _,_ => none

def assertion (both : Bool) (k : Target) (t : Tokens) : Option (Bool × Tokens) := do
  let (w,inside) ← RegExpLegacyReceiver.expect t
  let (.rc :: .comma :: tail) ← callArgs k (← member both inside) | none
  return (w,← close k (← message both tail))

def valueList : Tokens → Option Tokens
  | .lb :: .word "undefined" :: .comma :: .word "null" :: .comma :: .lc :: .rc ::
    .comma :: .word "true" :: .comma :: .word "false" :: .comma :: .decimal 0 ::
    .comma :: .decimal 1 :: .comma :: .text [115,116,114,105,110,103] :: .rb :: t =>
    begin "value" t
  | _ => none

def assertions (both : Bool) (t : Tokens) : Option (Expected × Tokens) := do
  let (fn,t) ← callable both t
  let (d,t) ← assertion both .descriptor t
  let (i,t) ← assertion both .literal t
  let (p,t) ← assertion both .prototype t
  let (v,t) ← assertion both .current (← valueList t)
  return (⟨fn,d,i,p,v⟩,← finish t)

def read : Tokens → Option Program
  | .lb :: .text a :: .comma :: .text b :: .rb :: t => do
    let inner ← descriptor (← begin "property" t)
    let expanded := actionsLoop inner
    let (w,rest) ← assertions expanded.isSome (expanded.getD inner)
    let tail ← if expanded.isSome then finish rest else some rest
    let [] ← finish tail | none
    return ⟨.pair (← resolve a) (← resolve b) expanded.isSome,w⟩
  | t => do
    let (w,[.rc]) ← assertions false (← descriptor (← RegExpLegacyReceiver.beginLoop t)) | none
    return ⟨.captures,w⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all allowed)
  read (ts.map (·.kind))

end JsProof.Test262.RegExpLegacyDirect
