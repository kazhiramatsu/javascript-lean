import Test262SmTypedFillIterator
import Test262TypedArrayFamily
import Test262TypedArrayInstance
import ObjectIntegrityCheck

/-!
Pinned typed-array harness interface, explicit identities and frozen arrays. Constructor addresses refer to an external constructor projection. Only constructor values, their order and identity are visible through these array iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)


structure Ctor where
  element : Element
  shared : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

-- The frozen order in sm/non262-TypedArray-shell.js differs from that of
-- testTypedArray.js. The pinned worker exposes Float16 and shared memory.
def order : List Element := [.int8,.uint8,.clamped,.int16,.uint16,
  .int32,.uint32,.float32,.float64,.float16]

inductive Group where
  | native | wrappers | any
  deriving Repr, DecidableEq, Lean.ToExpr

def listFor (shared : Bool) := order.map (fun e => Ctor.mk e shared)

def roster : Group → List Ctor
  | .native => listFor false
  | .wrappers => listFor true
  | .any => listFor false ++ listFor true

def Ctor.proto (c : Ctor) := if c.shared then
    128 + 2 * TypedArrayFamily.rank c.element else address .prototype c.element
def Ctor.id (c : Ctor) := if c.shared then c.proto+1 else address .constructor c.element
def Ctor.value (c : Ctor) := Value.object c.id

def Ctor.binding (c : Ctor) := c.element.name
def Ctor.base (c : Ctor) := Ctor.mk c.element false
def Ctor.lookup (c : Ctor) :=
  ((roster .wrappers).find? fun x => decide (x.id = c.id)).map Ctor.base

theorem membership (c : Ctor) : c ∈ roster .any ↔
    c.element ≠ .bigInt64 ∧ c.element ≠ .bigUint64 := by
  cases c with
  | mk e sh => cases e <;> cases sh <;> decide

theorem sizes : (roster .native).length = 10 ∧ (roster .wrappers).length = 10 ∧
    (roster .any).length = 20 := by decide

theorem identities : ((roster .any).map Ctor.id).Nodup ∧
    ((roster .any).map Ctor.proto).Nodup := by decide

theorem predicate (c : Ctor) :
    c.lookup = if c.shared && order.contains c.element then some c.base else none := by
  cases c with
  | mk e sh => cases e <;> cases sh <;> rfl

theorem no_bigint {c g} (hit : c ∈ roster g) :
    c.element ≠ .bigInt64 ∧ c.element ≠ .bigUint64 := by
  apply (membership c).mp
  cases g with
  | any => exact hit
  | native => exact List.mem_append_left _ hit
  | wrappers => exact List.mem_append_right _ hit

def frozen (g : Group) := Integrity.protect .frozen
  (Arrays.build (some SmSuperSpread.layout.array) (roster g).length
    ((roster g).map fun c => some c.value))

theorem readonly (g : Group) : Integrity.Holds .frozen (frozen g) :=
  Integrity.protect_holds _ _

def source (g : Group) := (SmSuperSpread.initial.allocate (frozen g)).2
def arrayId := SmSuperSpread.initial.nodes.length

def iteration (g : Group) : Option Unit := do
  let (xs,_) ← SmSuperSpread.spread (source g) arrayId (roster g).length
  guard (decide (xs = (roster g).map Ctor.value))

def Read (g : Group) := ∃ endState, SmSuperSpread.Spread (source g) arrayId (roster g).length
    ((roster g).map Ctor.value) endState

theorem exact_order {g} (ok : iteration g = some ()) : Read g := by
  obtain ⟨⟨xs,t⟩,step,done⟩ := unpack ok
  have same : xs = (roster g).map Ctor.value := of_decide_eq_true (guarded done)
  cases same
  exact ⟨_,SmSuperSpread.spread_iff.mp step⟩

end JsProof.Test262.SmTypedShell
