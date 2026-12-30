import Test262PromiseDictionarySyntax
import Test262PromiseCallableRead

/-!
Read both descriptor probes, parent and constructibility checks, and comparisons of captured callbacks for two separate enumerable keys. Local names are disjoint from constructors and assertion helpers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

structure Probe where
  length : PromiseCallable.Test
  name : PromiseCallable.Test
  ownPrototype : Bool
  isCtor : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  op : Variant
  shape : Probe
  different : List (String × String)
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message sameLine)
open GeneratorMeta (ascii)
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def before (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "Constructor",.lp,.word "executor",.rp,.lc,
    .word "executor",.lp,.word "function",.lp,.rp,.lc,.rc,.comma,
    .word "Test262Error",.dot,.word "thrower",.rp,.semi,.rc] ts
  let t ← take [.word "Constructor",.dot,.word "resolve",.eq,.word "function",
    .lp,.word "value",.rp,.lc,.word "return"] t
  guard (sameLine t)
  take [.word "value",.semi,.rc,.semi] t

def declare (name : String) := take [.word "var",.word name,.semi]

def pair (both : Bool) (base : String) (ts : Tokens) : Option Tokens := do
  let t ← declare (base ++ "OnFulfilled") ts
  if both then declare (base ++ "OnRejected") t else some t

def bind (base what : String) :=
  take [.word (base ++ "On" ++ what),.eq,.word ("on" ++ what),.semi]

def element (both : Bool) (base : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word base,.colon,.lc,.word "then",.colon,.word "function",
    .lp,.word "onFulfilled"] ts
  let t ← if both then take [.comma,.word "onRejected"] t else some t
  let t ← bind base "Fulfilled" (← take [.rp,.lc] t)
  let t ← if both then bind base "Rejected" t else some t
  take [.rc,.rc] t

def rows (both : Bool) (ts : Tokens) : Option Tokens := do
  let t ← pair both "second" (← pair both "first" ts)
  let t ← element both "first" (← take [.word "var",.word "input",.eq,.lc] t)
  let t ← element both "second" (← take [.comma] t)
  take [.rc,.semi] t

def note (param : Bool) (ts : Tokens) : Option Tokens := do
  if param then
    let ⟨.str _,_⟩::t ← take [.comma,.word "name",.plus] ts | none
    take [.rp,.semi] t
  else message ts

def descriptor (name field : String) (ts : Tokens) :
    Option (PromiseCallable.Test × Tokens) := do
  let (test,t) ← PromiseCallable.descriptor name ts
  let .descriptor none k .. := test | none
  guard (k = key field)
  return (test,t)

def probe (x : String) (param : Bool) (ts : Tokens) : Option (Probe × Tokens) := do
  let (l,t) ← descriptor x "length" ts
  let (n,t) ← descriptor x "name" t
  let t ← note param (← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",
    .dot,.word "getPrototypeOf",.lp,.word x,.rp,.comma,.word "Function",.dot,.word "prototype"] t)
  let (own,t) ← PromiseCallable.boolean (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",.dot,.word "call",.lp,
    .word x,.comma,.str (ascii "prototype"),.rp,.comma] t)
  let (ctor,t) ← PromiseCallable.boolean (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "isConstructor",.lp,.word x,.rp,.comma] (← note param t))
  let t ← note param (← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",
    .lp,.word x,.rp] (← note param t))
  return (⟨l,n,own,ctor⟩,t)

def distinct : Nat → Tokens → Option (List (String × String))
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let ⟨.word left,_⟩::⟨.comma,_⟩::⟨.word right,_⟩::t ←
      take [.word "assert",.dot,.word "notSameValue",.lp] ts | none
    return (left,right)::(← distinct fuel (← message t))

def launch (v : Variant) (ts : Tokens) : Option Tokens := do
  let (actual,t) ← PromiseDictionary.Read.call ts
  guard (v = actual)
  take [.word "Constructor",.comma,.word "input",.rp,.semi] t

def test (x : String) (ts : Tokens) : Option Tokens := do
  let ⟨.str _,_⟩::t ← take [.word "verifyElementFunction",.lp,.word x,.comma] ts | none
  take [.rp,.semi] t

def one (t : Tokens) : Option Program := do
  let (p,t) ← probe "firstOnFulfilled" false (← launch .all (← rows false t))
  let [d] ← distinct 1 t | none
  return ⟨.all,p,[d]⟩

def both (t : Tokens) : Option Program := do
  let t ← take [.word "function",.word "verifyElementFunction",.lp,.word "fn",
    .comma,.word "name",.rp,.lc] (← rows true t)
  let (p,t) ← probe "fn" true t
  let t ← launch .settled (← take [.rc] t)
  let t ← test "firstOnRejected" (← test "firstOnFulfilled" t)
  let [x,y,z] ← distinct 3 t | none
  return ⟨.settled,p,[x,y,z]⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← Read.before ts
  Read.one t <|> Read.both t
end JsProof.Test262.PromiseDictionaryElements
