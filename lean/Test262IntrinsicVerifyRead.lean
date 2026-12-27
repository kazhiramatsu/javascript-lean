import Test262IntrinsicVerifySyntax

/-!
The first typeof expression determines the path. Later assertions,
descriptor values that refer to it, and both helper operands must repeat
that path exactly. Descriptor keys are unique, including quoted keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (assertionEnd)
open ProxyOrigin.Read (literal)

def target (ts : Tokens) : Option (Target × Tokens) := do
  let (x,t) ← IntrinsicType.Read.path ts
  if let .field root "prototype" := x then
    if let some t := take [.lb,.word "Symbol",.dot] t then
      let (k,t) ← word t
      return (.symbolic root k,← take [.rb] t)
  return (.path x,t)

def assertion : List Runtime.Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def endTest (ts : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← take [.comma] ts)
  return (v,← assertionEnd t)

def throws (src : Target) (ctor : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let op := if ctor then [Runtime.Lexeme.word "new"] else []
  let t ← take (op ++ src.tokens ++ [.lp,.rp,.semi,.rc]) t
  assertionEnd t

def extra (src : Target) (ts : Tokens) : Option (Extra × Tokens) := do
  if let some t := take (assertion ++ [.word "typeof"] ++ src.tokens) ts then
    let (v,t) ← endTest t
    return (.repeatType v,t)
  if let some t := take (assertion ++ src.tokens ++ [.dot,.word "name"]) ts then
    let (v,t) ← endTest t
    return (.readName v,t)
  if let some t := throws src false ts then return (.attempts,← throws src true t)
  return (.none,ts)

def helper : Reader Bool
  | ⟨.word "verifyProperty",_⟩::⟨.lp,_⟩::ts => some (false,ts)
  | ⟨.word "verifyPrimordialProperty",_⟩::⟨.lp,_⟩::ts => some (true,ts)
  | _ => none

def selection (src : Target) (ts : Tokens) : Option (Selection × Tokens) := do
  if let some t := take (src.holder ++ [.comma] ++ src.label) ts then return (.direct,t)
  let t ← take (src.tokens ++ [.comma]) ts
  if let some t := take [.str (GeneratorMeta.ascii "name")] t then return (.name,t)
  return (.length,← take [.str (GeneratorMeta.ascii "length")] t)

structure Partial where
  value : Expected := .absent
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

def fieldName (name : String) (t : Tokens) : Option Tokens :=
  match take [.word name,.colon] t with
  | some t => some t
  | none => take [.str (GeneratorMeta.ascii name),.colon] t

def bit : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def next (src : Target) (a : Partial) (t : Tokens) : Option (Partial × Tokens) := do
  if let some t := fieldName "writable" t then
    guard a.writable.isNone
    let (b,t) ← bit t
    return ({ a with writable := some b },t)
  if let some t := fieldName "enumerable" t then
    guard a.enumerable.isNone
    let (b,t) ← bit t
    return ({ a with enumerable := some b },t)
  if let some t := fieldName "configurable" t then
    guard a.configurable.isNone
    let (b,t) ← bit t
    return ({ a with configurable := some b },t)
  let t ← fieldName "value" t
  let .absent := a.value | none
  if let some t := take src.tokens t then return ({ a with value := .self },t)
  let (v,t) ← literal t
  return ({ a with value := .literal v },t)

def fields (src : Target) : Nat → Partial → Tokens → Option Fields
  | 0,_,_ => none
  | fuel+1,a,t => do
    if let some [] := take [.rc,.rp,.semi] t then
      return ⟨a.value,← a.writable,← a.enumerable,← a.configurable⟩
    let (a,t) ← next src a t
    if let some t := take [.comma] t then return ← fields src fuel a t
    let some [] := take [.rc,.rp,.semi] t | none
    return ⟨a.value,← a.writable,← a.enumerable,← a.configurable⟩
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← ProtoRealm.Read.take (Read.assertion ++ [.word "typeof"]) ts
  let (src,t) ← Read.target t
  let (expected,t) ← Read.endTest t
  let (extra,t) ← Read.extra src t
  let (primordial,t) ← Read.helper t
  let (select,t) ← Read.selection src t
  let t ← ProtoRealm.Read.take [.comma,.lc] t
  return ⟨src,expected,extra,primordial,select,← Read.fields src 5 {} t⟩
end JsProof.Test262.IntrinsicVerify
