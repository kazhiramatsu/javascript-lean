import Test262TypedImmutableAtomicCoercion
import Test262AtomicAccessSyntax

/-!
Decode the full constructor selection, local bindings, literal methods, argument order, asserted exception or value and expected log. All messages and the expected return count survive in the proposal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableAtomic
open Values (Text Number)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness Slots)
open Objects.TypedArrays.Immutable (Access World Transferred)
open GeneratorMeta (V unpack repack guarded)
open Assignments (ascii)
open AtomicAccess (Request Fault Location)
open TypedArrayFamily (Family Features Visits)

abbrev Tokens := TypedImmutableGate.Tokens
def lexAll := TypedImmutableGate.lexAll

structure Program where
  op : AtomicAccess.Op
  index : Text
  operand : Text
  replacement : Option Text
  amount : Option Nat
  calls : List Text
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open TypedCallback.Read (binding raises same nat)
open KeyedTable.Read (take word text Reader)

def selectors (t : Tokens) : Option Tokens := do
  let ⟨.equal true true,_,_⟩::t ← take [.word "var",.word "waitableTypedArrayConstructors",.eq,.lb,.word "Int32Array",.rb,.semi,
    .word "if",.lp,.word "typeof",.word "BigInt64Array"] t | none
  take [.str (ascii "undefined"),
    .rp,.lc,.word "waitableTypedArrayConstructors",.dot,.word "push",.lp,
    .word "BigInt64Array",.rp,.semi,.rc] t

def head (t : Tokens) : Option Tokens :=
  take [.word "testWithAllTypedArrayConstructors",.lp,.word "function",.lp,
    .word "TA",.comma,.word "makeCtorArg",.rp,.lc,
    .word "var",.word "calls",.eq,.lb,.rb,.semi] t

def hook (name : String) (x : Nat) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.lc,.word "valueOf",.lp,.rp,.lc,.word "calls",.dot,.word "push",.lp]
    (← take (binding name) t)
  let (s,t) ← text t
  let ⟨.decimal value,_,false⟩::rest ← take [.rp,.semi,.word "return"] t | none
  guard (value = x)
  pure (s,← take [.semi,.rc,.rc,.semi] rest)

def view (t : Tokens) : Option Tokens := do
  take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.decimal 8,.rp,.rp,.semi]
    (← take (binding "ta") t)

def expected : Reader (List Text) := fun t => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "calls",.comma,.lb] t
  match take [.rb,.rp,.semi] t with
  | some tail => pure ([],tail)
  | none =>
    let (a,t) ← text t
    let (b,t) ← text (← take [.comma] t)
    pure ([a,b],← take [.rb,.rp,.semi] t)

def write (index : Text) : Reader Program := fun t => do
  let cas := (take (binding "expectedValue") t).isSome
  let (a,t) ← if cas then hook "expectedValue" 0 t else hook "value" 1 t
  let (b,t) ← if cas then do
      let (b,t) ← hook "replacementValue" 1 t
      pure (some b,t)
    else pure (none,t)
  let t ← take (raises "TypeError") (← view t)
  let (name,t) ← word (← take [.word "Atomics",.dot] t)
  let op ← AtomicAccess.opName name
  guard (mode op = .write ∧ cas = decide (op = .compareExchange))
  let t ← take [.lp,.word "ta",.comma,.word "index",.comma] t
  let t ← if cas then take [.word "expectedValue",.comma,.word "replacementValue"] t
    else take [.word "value"] t
  let (log,t) ← expected (← take [.rp,.semi,.rc,.rp,.semi] t)
  pure (⟨op,index,a,b,none,log⟩,t)

def readNotify (index : Text) : Reader Program := fun t => do
  let (a,t) ← hook "count" 1 t
  let t ← take same (← view t)
  let t ← take [.word "Atomics",.dot,.word "notify",.lp,.word "ta",.comma,
    .word "index",.comma,.word "count",.rp,.comma] t
  let (n,t) ← nat t
  let (log,t) ← expected (← take [.rp,.semi] t)
  pure (⟨.notify,index,a,none,some n,log⟩,t)

def endCall (hasList : Bool) :=
  let set := if hasList then "waitableTypedArrayConstructors" else "null"
  take [.rc,.comma,.word set,.comma,.lb,.str (ascii "immutable"),.rb,.rp,.semi]

end Read

def parse (ts : Tokens) : Option Program := do
  let (waitable,t) := match Read.selectors ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let (a,t) ← Read.hook "index" 0 (← Read.head t)
  let (p,t) ← if waitable then Read.readNotify a t else Read.write a t
  let [] ← Read.endCall waitable t | none
  pure p

end JsProof.Test262.TypedImmutableAtomic
