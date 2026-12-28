import Test262TypedCallback

/-!
The Script global this binding and the this value of an unbound
ordinary function coincide only in sloppy mode. For one-element inputs,
the final assignment to result is also the only invocation. Check that
multiplicity separately from the source assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackThis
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
  strict : Bool
  task : TypedCallback.Program
  deriving Repr, Lean.ToExpr

namespace Read

def reset := take [.word "result",.eq,.word "null",.semi]
def object := take (binding "o" ++ [.lc,.rc,.semi])

def thisCall (strict object : Bool) : Reader Call := fun t => do
  let (op,t) ← method (← take [.word "sample"] t)
  let t ← take (simple ++ [.word "result",.eq,.word "this",.semi,.rc]) t
  let supply : Reader (Option TypedCallback.Val) := fun t => do
    if let some t := take [.rp,.semi] t then return (none,t)
    if let some t := take [.comma,.word "undefined",.rp,.semi] t then
      return (some (.primitive .undef),t)
    guard object
    return (some .explicitThis,← take [.comma,.word "o",.rp,.semi] t)
  let (arg,t) ← supply t
  let expected : Reader TypedCallback.Val := fun t => do
    if let some t := take [.word "undefined"] t then return (.primitive .undef,t)
    if object then
      if let some t := take [.word "o"] t then return (.explicitThis,t)
    guard (!strict)
    return (.implicitThis,← take [.word "T"] t)
  let (want,t) ← expected (← take (same ++ [.word "result",.comma]) t)
  let tests := [TypedCallback.Read.test .logLength (.number (.ofNat 1)),
    ⟨.receiver 0,want⟩]
  return (⟨op,arg,none,.saveThis,.give .undef,.normal,tests⟩,← finish t)

end Read

def parse (t : Tokens) : Option Program := do
  let top := take (binding "T" ++ [.word "this",.semi]) t
  let strict := top.isNone
  let (f,t) ← family (top.getD t)
  let (cells,t) ← named f "sample" t
  guard (cells.length = 1)
  let (first,t) ← Read.thisCall strict false (← take [.word "var",.word "result",.semi] t)
  if strict then
    let (last,t) ← Read.thisCall strict true (← Read.object t)
    let [] ← take [.rc,.rp,.semi] t | none
    return ⟨true,⟨f,cells,[first,last]⟩⟩
  let (second,t) ← Read.thisCall strict false (← Read.reset t)
  let (last,t) ← Read.thisCall strict true (← Read.reset (← Read.object t))
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨false,⟨f,cells,[first,second,last]⟩⟩

def verify (strict : Bool) (p : Program) :=
  decide (p.strict = strict) && !p.task.calls.isEmpty && p.task.sample.check &&
    TypedCallback.verifyMode p.task strict

theorem sound {p : Program} {mode : Bool} (ok : verify mode p = true) :
    p.strict = mode ∧ TypedCallback.Passed p.task mode := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨same,live⟩,sample⟩,tested⟩ := ok
  refine ⟨of_decide_eq_true same,TypedCallback.successful ?_ sample tested⟩
  intro empty
  rw [empty] at live
  cases live

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.strict = strict ∧ TypedCallback.Passed p.task strict

theorem passOne {raw header body : String} {ts : Tokens} {p : Program} {mode : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify mode p = true) : Pass mode (script mode raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.TypedCallbackThis
