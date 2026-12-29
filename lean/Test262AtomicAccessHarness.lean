import Test262AtomicAccessIndices

/-!
Pinned testAtomics.js and testTypedArray.js callback rosters. Each constructor invocation has a fresh local typed array id over the named buffer. No callback leaks that id to another trial. DataView lacks the typed array slots. Assume Float16Array, Symbol, SharedArrayBuffer, resizable ArrayBuffer and no immutable-array factory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)

inductive Family where
  | nonView | poison | range
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Includes where
  | core | typed | atomics | both
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Slot where
  | index | value | expectedValue | replacementValue | count | timeout
  deriving Lean.ToExpr, DecidableEq, Repr

def Slot.name : Slot → String
  | .index => "index" | .value => "value" | .expectedValue => "expectedValue"
  | .replacementValue => "replacementValue" | .count => "count" | .timeout => "timeout"

def Op.slots : Op → List Slot
  | .load => [.index]
  | .compareExchange => [.index,.expectedValue,.replacementValue]
  | .notify => [.index,.count]
  | .wait | .waitAsync => [.index,.value,.timeout]
  | _ => [.index,.value]

/-- The first argument is the input of the surrounding callback. A generated
index is supplied by IdxGen. All other expressions are literals or names. -/
inductive Arg where
  | number (n : Nat) | bigint (n : Nat) | poisoned (slot : Slot) | generated
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Roster where
  | nonViews
  | nonInteger | nonWaitable | explicitEight
  | intViews | intWithoutPassthrough | bigViews
  | wait32 (n : Nat) | wait64 (n : Nat)
  deriving Lean.ToExpr, DecidableEq, Repr

def Roster.family : Roster → Family
  | .nonViews => .nonView
  | .nonInteger | .nonWaitable | .explicitEight => .poison
  | _ => .range

def Roster.includes : Roster → Includes
  | .explicitEight => .core
  | .nonInteger | .nonWaitable => .typed
  | .nonViews | .wait32 _ | .wait64 _ => .atomics
  | _ => .both

structure Program where
  roster : Roster
  op : Op
  args : List Arg
  typeCheck : Bool
  deriving Lean.ToExpr, Repr

inductive NonView where
  | null | undef | yes | no | boxedTrue | ten | pi | boxedFour | text | date | regexp
  | object | buffer | error | array | function | objectCtor | int32Ctor | dateCtor
  | math | atomics | dataView | shared | symbol
  deriving Repr, DecidableEq

def nonViews : List NonView :=
  [.null,.undef,.yes,.no,.boxedTrue,.ten,.pi,.boxedFour,.text,.date,.regexp,.object,
   .buffer,.error,.array,.function,.objectCtor,.int32Ctor,.dateCtor,.math,.atomics,
   .dataView,.shared,.symbol]

def signedUnsigned : List Element := [.int32,.int16,.int8,.uint32,.uint16,.uint8]
def floats : List Element := [.float64,.float32,.float16]
def typed : List Element := floats ++ signedUnsigned ++ [.clamped]
def explicit : List Element := [.int8,.uint8,.int16,.uint16,.uint32,.clamped,.float32,.float64]

def Roster.elements : Roster → List Element
  | .nonViews => []
  | .nonInteger => floats ++ [.clamped]
  | .nonWaitable => typed.filter fun e => decide (e ≠ .int32)
  | .explicitEight => explicit
  | .intViews | .intWithoutPassthrough => signedUnsigned
  | .bigViews => [.bigInt64,.bigUint64]
  | .wait32 _ => [.int32]
  | .wait64 _ => [.bigInt64]

def Roster.bytes : Roster → Nat
  | .bigViews => Element.bigInt64.bytes * 2
  | .wait32 n => Element.int32.bytes * n
  | .wait64 n => Element.bigInt64.bytes * n
  | _ => Element.int32.bytes * 2

inductive Factory where
  | passthrough | array | arrayLike | iterable | buffer | resizable | grown | shrunk
  deriving DecidableEq, Repr

/-- Only one script passes the filter in the exclude position. It ignores
the resulting makeCtorArg parameter, so every outer repetition has the
same callback body. The ES2025 host supplies all eight factories. -/
def Roster.factories : Roster → List (Option Factory)
  | .intWithoutPassthrough =>
    [some .array,some .arrayLike,some .iterable,some .buffer,some .resizable,some .grown,some .shrunk]
  | .intViews | .bigViews => [some .passthrough]
  | _ => [none]

inductive Receiver where
  | other (kind : NonView)
  | view (k : Element) (bytes : Nat)
  deriving Repr

def Receiver.fixed (k : Element) (bytes : Nat) : Fixed := ⟨1,0,k,bytes/k.bytes⟩

def Receiver.target : Receiver → Target
  | .other _ => ⟨none,false⟩
  | .view k n => ⟨some (Receiver.fixed k n).record,true⟩

def Receiver.allocates : Receiver → Bool
  | .other _ => true
  | .view k n => decide ((Receiver.fixed k n).size = n ∧ n ≤ 64)

theorem Receiver.accurate {k n} (ok : (Receiver.view k n).allocates = true) :
    (Receiver.fixed k n).size = n ∧ (Receiver.fixed k n).record.length = some (n/k.bytes) ∧
      (Receiver.fixed k n).view.Fits n := by
  have size := (of_decide_eq_true ok).1
  refine ⟨size,(Receiver.fixed k n).length,?_⟩
  have h := (Receiver.fixed k n).fits
  rw [size] at h
  exact h

structure Trial where
  receiver : Receiver
  edge : Option Edge
  deriving Repr

def Roster.trials (r : Roster) : List Trial :=
  match r.family with
  | .nonView => AtomicAccess.nonViews.map fun k => ⟨.other k,none⟩
  | .poison => r.elements.map fun e => ⟨.view e r.bytes,none⟩
  | .range => r.elements.flatMap fun e =>
    edges.map fun b => ⟨.view e r.bytes,some b⟩

def Program.probes (p : Program) :=
  (if p.typeCheck then 1 else 0) + p.roster.factories.length * p.roster.trials.length

theorem roster_sizes :
    nonViews.length = 24 ∧ Roster.nonInteger.trials.length = 4 ∧
    Roster.nonWaitable.trials.length = 9 ∧ Roster.explicitEight.trials.length = 8 ∧
    Roster.intViews.trials.length = 42 ∧ Roster.bigViews.trials.length = 14 ∧
    Roster.intWithoutPassthrough.factories.length *
      Roster.intWithoutPassthrough.trials.length = 294 ∧
    (Roster.wait32 n).trials.length = 7 ∧ (Roster.wait64 m).trials.length = 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AtomicAccess
