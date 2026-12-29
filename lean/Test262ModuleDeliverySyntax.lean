import Test262ModuleDeferredOrder
import Test262ModuleCoordinationSyntax

/-!
A dynamic deferred request returns a promise. The handler compares the
event log, reads one ordinary property, and compares again. In the
instrumented form the saved intrinsic is called explicitly on each
promise. The replacement counts calls and forwards both arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleDelivery
open Values
open Modules (File)

structure Entry where
  setup : String
  target : String
  binding : String
  key : String
  before : List Datum
  after : List Datum
  count : Option Nat
  deriving Repr

structure Program where
  name : String
  entry : Entry
  deps : List (String × ModuleDeferredGraph.Dependency)
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync (Reader)
open ModuleAsync.Read (take sameLine)
open ModuleCoordination.Read (side specifier arrow)
open ModuleDeferredGraph.Read (step localName others read_all Dependencies)
open ModuleSourceBinding.Read (parse Parsed parsed)
open ModuleSourceRealm.Read (ending)

def intrinsic := [Lexeme.word "Promise",.dot,.word "prototype",.dot,.word "then"]
def saved := [Lexeme.word "originalThen",.dot,.word "call",.lp]

def install (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "var",.word "thenCallCount",.eq,.number 0,.semi,
      .word "var",.word "originalThen",.eq] ++ intrinsic ++ [.semi] ++ intrinsic ++
      [.eq,.word "function",.lp,.word "onFulfilled",.comma,.word "onRejected",.rp,.lc,
       .word "thenCallCount"]) ts
  guard (sameLine t)
  let t ← take [.increment,.semi,.word "return"] t
  guard (sameLine t)
  take (saved ++ [.word "this",.comma,.word "onFulfilled",.comma,.word "onRejected",
    .rp,.semi,.rc,.semi,.word "thenCallCount",.eq,.number 0,.semi,.word "var",.word "p",.eq]) t

def restore : Reader Nat := fun ts => do
  let ⟨.number n,_⟩ :: t ← take (intrinsic ++ [.eq,.word "originalThen",.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "thenCallCount",.comma]) ts | none
  return (n,← ending t)

def request : Reader String := fun ts => do
  let (owner,t) ← specifier (← take [.word "import",.dot,.word "defer",.lp] ts)
  return (owner,← take [.rp] t)

def callback (watched : Bool) : Reader (String × Option Nat) := fun ts => do
  let prefixTokens := if watched then [.semi] ++ saved ++ saved ++ [.word "p",.comma]
    else [.dot,.word "then",.lp]
  let (x,t) ← ModuleLive.Parse.binding (← take prefixTokens ts)
  guard (localName x && !["originalThen","thenCallCount"].contains x)
  let t ← take [.lc] (← arrow t)
  if watched then
    let (n,t) ← restore t
    return ((x,some n),t)
  return ((x,none),t)

def tail (watched : Bool) (ts : Tokens) : Option Unit := do
  let closing := if watched then [Lexeme.comma] else [Lexeme.dot,.word "then",.lp]
  let [] ← take ([.rc,.rp] ++ closing ++ [.word "$DONE",.comma,.word "$DONE",.rp,.semi]) ts
    | none
  return ()

def entry (ts : Tokens) : Option Entry := do
  let (setup,t) ← side ts
  let changed := install t
  let (target,t) ← request (changed.getD t)
  let ((x,n),t) ← callback changed.isSome t
  let (.compare before,t) ← step t | none
  let (.enter y k,t) ← step t | none
  guard (x == y && k != "then")
  let (.compare after,t) ← step t | none
  let _ ← tail changed.isSome t
  return ⟨setup,target,x,k,before,after,n⟩

def decode : List File → Option Program
  | [] => none
  | r::fs => do return ⟨r.name,← parse entry r,← others fs⟩

inductive Reads : List File → Program → Prop where
  | graph : Parsed entry r e → Dependencies fs ds → Reads (r::fs) ⟨r.name,e,ds⟩

theorem decoded {files p} (h : decode files = some p) : Reads files p := by
  cases files with
  | nil => cases h
  | cons r fs =>
    unfold decode at h
    obtain ⟨_,e,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨_,d,h⟩ := Objects.Assign.bind_some_iff.mp h
    cases h
    exact .graph (parsed e) (read_all d)

end Read
end JsProof.Test262.ModuleDelivery
