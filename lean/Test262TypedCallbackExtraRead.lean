import Test262TypedCallback
import Test262TypedArrayOrdinaryKeys

/-!
Additional own properties can be installed before a callback.
The arguments object saved on each invocation is observed either
directly by index or through a temporary binding. Every assignment to
the temporary is linked to its own run of assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackExtra
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)


abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  writes : List TypedArrayOrdinary.Action
  task : TypedCallback.Program
  deriving Repr, Lean.ToExpr

namespace Read

def assignment (k : Key) (d : Datum) : TypedArrayOrdinary.Action :=
  .property false (.fixed k) (.put d) (.normal (flag true))

def property : Reader TypedArrayOrdinary.Action := fun t => do
  let t ← take [.word "sample"] t
  if let some t := take [.dot,.word "foo",.eq] t then
    let (d,t) ← datum t
    return (assignment (key "foo") d,← take [.semi] t)
  let (s,t) ← text (← take [.lb] t)
  let (d,t) ← datum (← take [.rb,.eq] t)
  guard (s = ascii "foo" ∨ s = ascii "0")
  return (assignment (.string s) d,← take [.semi] t)

def symbolic : Reader TypedArrayOrdinary.Action := fun t => do
  let (_,t) ← text (← take [.word "sample",.lb,.word "Symbol",.lp] t)
  let (d,t) ← datum (← take [.rp,.rb,.eq] t)
  return (assignment (.symbol 64) d,← take [.semi] t)

def selected (i : Nat) : Reader Check := fun t => do
  let t ← take (same ++ [.word "result"]) t
  let member : Reader Query := fun t => do
    if let some t := take [.dot,.word "length"] t then return (.argLength i,t)
    let (j,t) ← index t
    return (.arg i j,t)
  let (actual,t) ← member t
  let (wanted,t) ← expected false false (← take [.comma] t)
  return (⟨actual,wanted⟩,← finish t)

def group : Nat → Reader (List Check)
  | 0,_ => none
  | n+1,t => do
    let (i,t) ← index (← take [.word "result",.eq,.word "results"] t)
    let (xs,t) ← checks (selected i) 8 (← take [.semi] t)
    if (take [.word "result"] t).isSome then
      let (ys,t) ← group n t
      return (xs ++ ys,t)
    return (xs,t)

def arguments (alias : Bool) : Reader (List Check) := fun t => do
  let (first,t) ← checks (logTest false false "results") 16 t
  if alias then
    let (rest,t) ← group 8 t
    return (first ++ rest,t)
  return (first,t)

def invoke (alias : Bool) : Reader Call := fun t => do
  let (m,t) ← method (← take [.word "sample"] t)
  let (ans,t) ← ret false (← take (simple ++ [.word "results",.dot,.word "push",
    .lp,.word "arguments",.rp,.semi]) t)
  let (arg,t) ← close false t
  let (tests,t) ← arguments alias t
  return (⟨m,arg,none,.saveArgs,ans,.normal,tests⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (kind,t) ← family t
  let (cells,t) ← named kind "sample" t
  let t ← logInit "results" t
  let alias := take [.word "var",.word "result",.semi] t
  let (prop,t) ← Read.property (alias.getD t)
  let sym := Read.symbolic t
  let writes := prop :: (match sym with | none => [] | some (a,_) => [a])
  let (call,t) ← Read.invoke alias.isSome ((sym.map Prod.snd).getD t)
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨writes,⟨kind,cells,[call]⟩⟩
end JsProof.Test262.TypedCallbackExtra
