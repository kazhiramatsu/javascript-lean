import Test262PromiseDictionaryRejection

/-!
The bigint token is an indivisible zero literal. Keep it separate from the number zero and a trailing identifier. Parse direct calls and a finite promise chain whose arguments are evaluated by their own callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryTypes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
abbrev Tokens := Runtime.Tokens

def lexOne (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '0','n'::tail => do
    guard (!tail.head?.any idPart)
    return (.symbol (.word "0n"),tail)
  | _,_ => PromiseMethod.extra line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← lexOne line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Promise dictionary token"

inductive Change where
  | original | missing | null | emptyResult
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Argument where
  | literal (v : Datum)
  | symbol
  | input (n : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  op : Variant
  edit : Change
  args : List Argument
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message sameLine)
open PromiseDictionary.Read (invoke startAsync)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  match ts with
  | ⟨.word "0n",_⟩::t => return (.literal (.big 0),t)
  | ⟨.word "Symbol",_⟩::t => return (.symbol,← take [.lp,.rp] t)
  | ⟨.lc,_⟩::⟨.word "key",_⟩::⟨.colon,_⟩::⟨.number n,_⟩::⟨.rc,_⟩::t => return (.input n,t)
  | _ =>
    let (.literal x,t) ← PromiseMethod.literal ts | none
    return (.literal x,t)

def setup (ts : Tokens) : Option (Change × Tokens) := do
  if let some ts := take [.word "delete",.word "Promise",.dot,.word "resolve",.semi] ts then
    return (.missing,ts)
  if let some ts := take [.word "Promise",.dot,.word "resolve",.eq] ts then
    if let some ts := take [.word "null",.semi] ts then return (.null,ts)
    let ts ← take [.word "function",.lp,.rp,.lc,.word "return"] ts
    guard (sameLine ts)
    return (.emptyResult,← take [.lc,.rc,.semi,.rc,.semi] ts)
  return (.original,ts)

def method (ts : Tokens) : Option (Variant × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "throwsAsync",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "return"] ts
  guard (sameLine ts)
  invoke ts

def direct (ts : Tokens) : Option Program := do
  let (edit,ts) ← setup ts
  let (op,ts) ← method (← startAsync ts)
  let (arg,ts) ← argument ts
  let t ← message (← take [.rp,.semi,.rc] ts)
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨op,edit,[arg]⟩

def check (ts : Tokens) : Option (Argument × Tokens) := do
  guard (sameLine ts)
  let (x,t) ← argument (← take [.word "check",.lp] ts)
  let ⟨.comma,_⟩::⟨.str _,_⟩::⟨.rp,_⟩::t := t | none
  return (x,t)

def chain : Nat → Tokens → Option (List Argument)
  | _,[⟨.semi,_⟩,⟨.rc,_⟩,⟨.rp,_⟩,⟨.semi,_⟩] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← check (← take [.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "return"] t)
    return x :: (← chain n (← take [.semi,.rc,.rp] t))

def nested (ts : Tokens) : Option Program := do
  let t ← take [.word "asyncTest",.lp,.word "function",.lp,.rp,.lc,.word "function",
    .word "check",.lp,.word "value",.comma,.word "msg",.rp,.lc,.word "return"] ts
  guard (sameLine t)
  let (op,t) ← method t
  let (x,t) ← check (← take [.word "value",.rp,.semi,.rc,.comma,.word "msg",.rp,.semi,
    .rc,.word "return"] t)
  let rest ← chain 7 t
  return ⟨op,.original,x::rest⟩

end Read

def parse (ts : Tokens) := Read.direct ts <|> Read.nested ts
end JsProof.Test262.PromiseDictionaryTypes
