import Test262IntlSegmentsProbe
import Test262PromiseMethodLex

/-!
Recognize all assertions on containing, including each explicitly
incompatible receiver and the final call with the genuine receiver.
Property value and descriptor flags are retained for checking.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseMethod (take message)
open GeneratorMeta (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Action where
  | metadata (field : Attr) (value : V) (writable enumerable configurable : Bool)
  | iteratorName (value : Text)
  | typeName (value : Text)
  | branding (value : Text) (xs : List Receiver)
  deriving Repr, Lean.ToExpr

structure Program where
  text : Text
  action : Action
  deriving Repr, Lean.ToExpr

namespace Read

def literal : PromiseMethod.Reader V
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 9)
    return (num n,t)
  | _ => none

def prop (text : Text) (ts : Tokens) : Option Program := do
  let ⟨.str field,_⟩::t ← take [.word "segment",.dot,.word "containing",.comma] ts | none
  let attr ← if field = ascii "length" then some Attr.length else
    if field = ascii "name" then some Attr.name else none
  let (v,t) ← literal (← take [.comma,.lc,.word "value",.colon] t)
  let (w,t) ← IntrinsicVerify.Read.bit (← take [.comma,.word "writable",.colon] t)
  let (e,t) ← IntrinsicVerify.Read.bit (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← IntrinsicVerify.Read.bit (← take [.comma,.word "configurable",.colon] t)
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨text,.metadata attr v w e c⟩

def receiver : PromiseMethod.Reader Receiver
  | ⟨.word "undefined",_⟩::t => some (.undefined,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "true",_⟩::t => some (.boolean,t)
  | ⟨.str [],_⟩::t => some (.text,t)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.symbol,t)
  | ⟨.number 1,_⟩::t => some (.number,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.object,t)
  | t => do
    let tail ← take [.word "Intl",.dot,.word "Segmenter"] t
    if let some rest := take [.dot,.word "prototype"] tail then return (.prototype,rest)
    return (.constructor,tail)

def calls : Nat → Tokens → Option (List Receiver)
  | 0,_ => none
  | n+1,t => do
    let t ← take [.word "assert",.dot] t
    if let some s := take [.word "sameValue",.lp] t then
      let [] ← message (← take [.word "undefined",.comma,.word "containing",.dot,.word "call",
        .lp,.word "segment",.comma,.minus,.number 1,.rp] s) | none
      return []
    let ⟨.arrow,false⟩::s ← take [.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t | none
    let (x,s) ← receiver (← take [.word "containing",.dot,.word "call",.lp] s)
    let s ← message (← take [.rp] s)
    return x :: (← calls n s)

def creation : PromiseMethod.Reader Text := fun t => do
  let ⟨.str s,_⟩::t ← take [.eq,.lp,.word "new",.word "Intl",.dot,.word "Segmenter",.lp,
    .rp,.rp,.dot,.word "segment",.lp] t | none
  return (s,← take [.rp] t)

def equal : List Runtime.Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def iterator (ts : Tokens) : Option Program := do
  let (s,t) ← creation ts
  let ⟨.str value,_⟩::t ← take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.dot,
    .word "name",.semi,.word "assert",.dot,.word "sameValue",.lp] t | none
  let [] ← message (← take [.comma,.word "ss"] t) | none
  return ⟨s,.iteratorName value⟩

def direct (ts : Tokens) : Option Program := do
  let (s,t) ← creation ts
  let t ← take [.semi] t
  if let some tail := take [.word "verifyProperty",.lp] t then return ← prop s tail
  if let some tail := take [.word "const",.word "containing",.eq,.word "segment",.dot,
      .word "containing",.semi] t then
    let ⟨.str kind,_⟩::tail ← take [.word "typeof",.word "containing",.comma] (← take equal tail)
      | none
    let xs ← calls 10 (← message tail)
    guard (!xs.isEmpty)
    return ⟨s,.branding kind xs⟩
  let ⟨.str kind,_⟩::tail ← take [.word "typeof",.word "segment",.dot,.word "containing",
    .comma] (← take equal t) | none
  let [] ← message tail | none
  return ⟨s,.typeName kind⟩

end Read

def parse : Tokens → Option Program
  | ⟨.word "const",_⟩::⟨.word "segment",_⟩::t => Read.direct t
  | ⟨.word "let",_⟩::⟨.word "ss",_⟩::t => Read.iterator t
  | _ => none

end JsProof.Test262.IntlSegments
