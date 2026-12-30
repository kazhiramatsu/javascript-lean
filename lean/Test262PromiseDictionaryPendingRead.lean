import Test262PromiseDictionaryCheckRead
import Test262PromiseDictionaryRejection

/-!
Pending native promises expose requested resolving functions by assignment in the executor. Keep their bindings distinct from each other and from the intrinsic constructors. Preserve the order of the later calls on those bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryPending
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant Expect)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

structure Binding where
  name : String
  keyName : String
  reject : Bool
  deriving Repr, Lean.ToExpr

inductive Argument where
  | literal (d : Datum)
  | saved
  deriving Repr, Lean.ToExpr

abbrev Instruction := String × Argument

inductive Work where
  | only (defer : Bool)
  | many (saved : Bool) (bindings : List Binding) (order : List Instruction)
  deriving Repr, Lean.ToExpr

inductive Report where
  | rejected (expected : Expect)
  | returned (tests : List PromiseDictionary.Check.Test)
  deriving Repr, Lean.ToExpr

structure Program where
  op : Variant
  work : Work
  report : Report
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take sameLine)
open PromiseDictionary.Read (declareError startAsync invoke onReject)

def single (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "p",.eq,.word "new",.word "Promise",.lp,.word "function",
    .lp,.word "_",.comma,.word "reject",.rp,.lc] (← declareError ts)
  let defer := take [.word "Promise",.dot,.word "resolve",.lp,.rp,.dot,.word "then",.lp,
    .word "function",.lp,.rp,.lc] t
  let t ← take [.word "reject",.lp,.word "error",.rp,.semi,.rc,.rp,.semi] (defer.getD t)
  let t ← if defer.isSome then take [.rc,.rp,.semi] t else some t
  let (v,t) ← invoke (← startAsync t)
  let expected ← onReject (← take [.lc,.word "key",.colon,.word "p",.rc] t)
  return ⟨v,.only defer.isSome,.rejected expected⟩

def names := ["resolveFirst","resolveSecond","resolveThird","rejectFirst","rejectSecond","rejectThird"]

def declared (ts : Tokens) : Option (List String × Tokens) := do
  let ⟨.word a,_⟩::t ← take [.word "var"] ts | none
  let ⟨.word b,_⟩::t ← take [.comma] t <|> take [.semi,.word "var"] t | none
  let ⟨.word c,_⟩::t ← take [.comma] t <|> take [.semi,.word "var"] t | none
  guard ([a,b,c].all names.contains && a != b && b != c && a != c)
  return ([a,b,c],← take [.semi] t)

def promise (name : String) (names : List String) (ts : Tokens) :
    Option (Binding × Tokens) := do
  let t ← take [.word name,.colon,.word "new",.word "Promise",.lp,
    .word "function",.lp] ts
  let rejected := take [.word "_",.comma,.word "reject"] t
  let param := if rejected.isSome then "reject" else "resolve"
  let t ← rejected <|> take [.word "resolve"] t
  let ⟨.word x,_⟩::t ← take [.rp,.lc] t | none
  guard (names.contains x)
  let t ← take [.eq,.word param,.semi,.rc,.rp] t
  return (⟨x,name,rejected.isSome⟩,t)

def instruction (names : List String) (saved : Bool) (ts : Tokens) :
    Option (Instruction × Tokens) := do
  let ⟨.word name,_⟩::⟨.lp,_⟩::t := ts | none
  guard (names.contains name)
  if let some (.literal d,ts) := PromiseMethod.literal t then
    return ((name,.literal d),← take [.rp,.semi] ts)
  guard saved
  return ((name,.saved),← take [.word "error",.rp,.semi] t)

def result (ts : Tokens) : Option Report := do
  let t ← take [.dot,.word "then",.lp,.word "function",.lp,.word "result",.rp,.lc] ts
  let (tests,t) ← PromiseDictionary.Check.Read.checks "result" 15 t
  let .same (.parent none) (.scalar .null)::_ := tests | none
  let [] ← take [.rc,.rp,.semi,.rc,.rp,.semi] t | none
  return .returned tests

def combinedReject (ts : Tokens) : Option Expect := do
  let t ← take [.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str _,_⟩::t ← take [.word "new",.word "Test262Error",.lp] t | none
  let t ← take [.rp,.semi,.rc,.comma,.word "function",.lp,.word "reason",.rp,.lc] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "reason",.comma,.word "error"] t
  let [] ← take [.rc,.rp,.semi,.rc,.rp,.semi] (← PromiseMethod.message t) | none
  return .saved

def many (ts : Tokens) : Option Program := do
  let saved := declareError ts
  let (xs,t) ← declared (saved.getD ts)
  let t ← take [.word "var",.word "input",.eq,.lc] t
  let (a,t) ← promise "first" xs t
  let (b,t) ← promise "second" xs (← take [.comma] t)
  let (c,t) ← promise "third" xs (← take [.comma] t)
  guard (a.name != b.name && b.name != c.name && a.name != c.name)
  let t ← take [.rc,.semi,.word "var",.word "combined",.eq] t
  let (op,t) ← invoke t
  let (i,t) ← instruction xs saved.isSome (← take [.word "input",.rp,.semi] t)
  let (j,t) ← instruction xs saved.isSome t
  let (k,t) ← instruction xs saved.isSome t
  let t ← take [.word "combined"] (← startAsync t)
  let work := Work.many saved.isSome [a,b,c] [i,j,k]
  if let some tests := result t then return ⟨op,work,tests⟩
  guard saved.isSome
  return ⟨op,work,.rejected (← combinedReject t)⟩

end Read

def parse (ts : Tokens) := Read.single ts <|> Read.many ts
end JsProof.Test262.PromiseDictionaryPending
