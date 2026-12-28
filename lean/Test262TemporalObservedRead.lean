import Test262TemporalObservedLog
import Test262TemporalOptionsRead

/-!
Closed Scripts with two arrays, a property bag observer, one or
two freshly constructed Temporal values, a RangeError assertion and
an element-wise comparison. The constructors, property order and
diagnostic strings are consumed from the input.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalLex (take Reader word string)
abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalInvalid.lexAll

structure Program where
  expected : List Text
  bag : Bag
  first : Fixture
  other : Option Fixture
  method : TemporalInvalid.Op
  deriving Repr, Lean.ToExpr

namespace Read

def fields := TemporalOptions.fields ++
  ([.relativeTo,.roundingIncrement,.timeZone] : List Field)

def scalar : Reader Entry
  | ⟨.js (.number n),_⟩::ts => some (.natural n,ts)
  | ⟨.js (.str text),_⟩::ts => some (.text text,ts)
  | ⟨.js (.word "undefined"),_⟩::ts => some (.absent,ts)
  | _ => none

def bag : Nat → Reader Bag
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rc] ts then return ([],t)
    let (key,t) ← word ts
    let f ← fields.find? (fun v => v.name == key)
    let (x,t) ← scalar (← take [.colon] t)
    if let some t := take [.rc] t then return ([(f,x)],t)
    let (xs,t) ← bag n (← take [.comma] t)
    guard (!xs.any (fun entry => decide (entry.1 = f)))
    return ((f,x)::xs,t)

def arrays : Reader (List Text × Bag) := fun ts => do
  let t ← take [.word "const",.word "expected",.eq,.lb] ts
  let (log,t) ← TemporalOptions.Read.strings 64 t
  let t ← take [.semi,.word "const",.word "actual",.eq,.lb,.rb,.semi,
    .word "const",.word "options",.eq,.word "TemporalHelpers",.dot,.word "propertyBagObserver",
    .lp,.word "actual",.comma,.lc] t
  let (props,t) ← bag 16 t
  let (name,t) ← string (← take [.comma] t)
  guard (name = ascii "options")
  return ((log,props),← take [.rp,.semi] t)

def fixture (name : String) : Reader Fixture := fun ts => do
  let t ← take [.word "const",.word name,.eq] ts
  let (input,t) ← TemporalConstruct.construct t
  return (⟨name,input⟩,← take [.semi] t)

def tail (ts : Tokens) : Option Unit := do
  let (_,t) ← string (← take [.word "options",.rp,.semi,.rc,.comma] ts)
  let (_,t) ← string (← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "actual",.comma,.word "expected",.comma] t)
  let [] ← take [.rp,.semi] t | none

end Read

def parse (ts : Tokens) : Option Program := do
  let ((expected,props),t) ← Read.arrays ts
  let (a,t) ← Read.fixture "instance" t
  let optional := Read.fixture "other" t
  let b := optional.map Prod.fst
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ((optional.map Prod.snd).getD t)
  let (first,op,t) ← TemporalOptions.Read.target a b t
  guard first
  Read.tail t
  return ⟨expected,props,a,b,op⟩

end JsProof.Test262.TemporalObserved
