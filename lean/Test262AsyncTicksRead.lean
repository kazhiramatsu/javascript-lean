import Test262BindingLex

/-!
A concurrent .then chain races a single for-await loop. All observation
labels and the expected string array are read from the source. The three
iterator constructions differ in whether next directly returns a result,
a native promise for a result, or a synchronous iterator result whose
value the async-from-sync adapter must unwrap.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Destructuring.Read (take)
open Destructuring (Reader)
open Values (Text)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll

inductive Iterator where
  | direct
  | wrapped
  | sync
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Hook where
  | inherited (label : Text)
  | ownThrow (caught : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  expected : List Text
  ticks : List Text
  mode : Iterator
  hook : Hook
  before : Text
  during : Option Text
  after : Text
  deriving Repr, Lean.ToExpr

def strings : Nat → Reader (List Text)
  | 0,_ => none
  | _+1,⟨.rb,_⟩ :: ts => some ([],ts)
  | n+1,⟨.str label,_⟩ :: tail => do
    if let some rest := take [.rb] tail then return ([label],rest)
    let (more,rest) ← strings n (← take [.comma] tail)
    return (label :: more,rest)
  | _,_ => none

def adapterDefinition (ts : Tokens) : Option (Iterator × Tokens) := do
  let some ts := take [.word "function",.word "toAsyncIterator",.lp,.word "iterable",.rp,
      .lc,.word "return"] ts | return (.sync,ts)
  let ⟨.lc,false⟩ :: tail := ts | none
  let tail ← take [.lb,.word "Symbol",.dot,.word "asyncIterator",.rb,.lp,.rp,.lc] tail
  let finish := take [.rc,.rc,.semi,.rc]
  let result := take [.dot,.word "iterator",.rb,.lp,.rp,.semi]
  if let ⟨.word "return",_⟩ :: ⟨.word "iterable",false⟩ :: ⟨.lb,_⟩ ::
      ⟨.word "Symbol",_⟩ :: rest := tail then
    return (.direct,← finish (← result rest))
  let rest ← result (← take [.word "var",.word "iter",.eq,.word "iterable",.lb,.word "Symbol"] tail)
  let ⟨.lc,false⟩ :: rest ← take [.word "return"] rest | none
  let ⟨.word "Promise",false⟩ :: rest ← take [.word "next",.lp,.rp,.lc,.word "return"] rest | none
  let rest ← take [.dot,.word "resolve",.lp,.word "iter",.dot,.word "next",.lp,.rp,.rp,.semi,
    .rc,.rc,.semi] rest
  return (.wrapped,← finish rest)

def push (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str label,_⟩ :: tail ← take [.word "actual",.dot,.word "push",.lp] ts | none
  return (label,← take [.rp] tail)

def statement (ts : Tokens) : Option (Text × Tokens) := do
  let (label,tail) ← push ts
  return (label,← take [.semi] tail)

def constructorKey (ts : Tokens) : Option Tokens := do
  let ⟨.str key,_⟩ :: rest ← take [.comma] ts | none
  guard (key = (bytes "constructor").map Char.toNat)
  take [.comma,.lc,.word "get",.lp,.rp,.lc] rest

def ownGetter (ts : Tokens) : Option Tokens := do
  let rest ← constructorKey (← take [.word "Object",.dot,.word "defineProperty",.lp,.word "p"] ts)
  let ⟨.word "new",false⟩ :: rest ← take [.word "throw"] rest | none
  take [.word "Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi] rest

def prototypeGetter (ts : Tokens) : Option (Text × Tokens) := do
  let rest ← constructorKey (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "Promise",.dot,.word "prototype"] ts)
  let (label,rest) ← statement rest
  let ⟨.word "Promise",false⟩ :: rest ← take [.word "return"] rest | none
  return (label,← take [.semi,.rc,.comma,.word "configurable",.colon,.word "true",.comma,
    .rc,.rp,.semi] rest)

def arrow (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩ :: rest ← take [.lp,.rp] ts | none
  return rest

def resolved := take [.word "Promise",.dot,.word "resolve",.lp,.number 0,.rp]

def iterate (mode : Iterator) (ts : Tokens) : Option (Option Text × Tokens) := do
  let ts ← take [.word "for",.word "await",.lp,.word "var",.word "x",.word "of"] ts
  let tail ← if mode = .sync then take [.lb,.word "p",.rb,.rp] ts else
    take [.word "toAsyncIterator",.lp,.lb,.word "p",.rb,.rp,.rp] ts
  if let some more := take [.semi] tail then return (none,more)
  let (label,rest) ← statement (← take [.lc] tail)
  return (some label,← take [.rc] rest)

def chain : Nat → Reader (List Text)
  | 0,_ => none
  | n+1,ts => do
    let ts ← arrow (← take [.dot,.word "then",.lp] ts)
    if let some more := take [.lc] ts then
      let rest ← take [.word "assert",.dot,.word "compareArray",.lp,
        .word "actual",.comma,.word "expected"] more
      let rest := match rest with
        | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: tail => tail
        | _ => rest
      return ([],← take [.rp,.semi,.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,
        .word "$DONE",.rp,.semi] rest)
    let (label,rest) ← push ts
    let (labels,tail) ← chain n (← take [.rp] rest)
    return (label :: labels,tail)

def parse (ts : Tokens) : Option Program := do
  let (expected,ts) ← strings (ts.length+1) (← take [.word "var",.word "expected",.eq,.lb] ts)
  let (mode,ts) ← adapterDefinition (← take [.semi,.word "var",.word "actual",.eq,.lb,.rb,.semi] ts)
  let ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ts := ts | none
  let ts ← resolved (← take [.word "f",.lp,.rp,.lc,.word "var",.word "p",.eq] ts)
  let ts ← take [.semi] ts
  let own := ownGetter ts
  let (before,ts) ← statement (own.getD ts)
  let (during,ts) ← iterate mode ts
  let (after,ts) ← statement ts
  let (ticks,ts) ← chain (ts.length+1) (← resolved (← take [.rc] ts))
  if own.isSome then
    guard (mode = .sync)
    let (caught,tail) ← push (← arrow (← take [.word "f",.lp,.rp,.dot,.word "catch",.lp] ts))
    let [] ← take [.rp,.semi] tail | none
    return ⟨expected,ticks,mode,.ownThrow caught,before,during,after⟩
  let (label,tail) ← prototypeGetter ts
  let [] ← take [.word "f",.lp,.rp,.semi] tail | none
  return ⟨expected,ticks,mode,.inherited label,before,during,after⟩

end JsProof.Test262.AsyncTicks
