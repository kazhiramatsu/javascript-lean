import Test262SmTypedShell
import Test262SmTypedSetGate
import ObjectTypedCopy
import ObjectTypedRegionLaws
import ObjectBufferSlots

/-!
An empty live donor has length zero. A detached donor has no valid length. Resolve the branded buffer getter and keep both node identities through transfer. The latter case rejects every destination kind before any cloning or conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEmpty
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

open SmTypedShell (Ctor Group roster)


open Buffers (Slots)
open SmTypedSet (live config bytesOf)
open TypedArrays (Witness)
open TypedArrays.Entry (Enter)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Copy (Route plan Path)
abbrev Count := Option Nat
def size (n : Count) := n.getD 0

def Init (e : Element) : Count → Prop
  | none => Enter (some 10) .omitted (.ok .empty) ∧ Initialized e .absent ⟨none,0⟩
  | some n => Enter (some 10) (.number (.ofNat n)) (.ok (.size n)) ∧
    Initialized e (.count n) ⟨none,n⟩

theorem init {n : Count} (small : size n ≤ 4096) (e : Element) : Init e n := by
  cases n with
  | none => exact ⟨.empty,.absent⟩
  | some k =>
    have bound : k ≤ ArraySearch.limit := Nat.le_trans small (by decide)
    exact ⟨.size (DataViews.index_natural bound),.count⟩

def capacity : Slots → Capacity
  | .array b _ | .shared b _ => .live b
  | .detached _ => .detached

def block (n : Nat) := Slots.array n none
structure Transfer (n : Nat) : Prop where
  allocated : Slots.create false n none = some (block n)
  detached : (block n).detach = some (.detached none)
  before : Buffers.inspect .detached (some (block n)) = .normal (flag false)
  after : Buffers.inspect .detached (some (.detached none)) = .normal (flag true)
  zero : Buffers.inspect (.byteLength false) (some (.detached none)) = .normal (num 0)

theorem moved {n : Nat} (small : n ≤ 65536) : Transfer n := by
  have bound : n < 2^53 := Nat.lt_of_le_of_lt small (by decide)
  have allocated : Slots.create false n none = some (block n) := by
    unfold Slots.create
    rw [ite_eq_left ⟨Nat.le_refl _,bound⟩]
    rfl
  exact ⟨allocated,rfl,rfl,rfl,rfl⟩

def captured (e : Element) (n : Nat) :=
  let s := (config e n).store (live e n)
  let g := TypedArrayInstances.Getter.buffer
  let h := projection e .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ cb : Calls Unit, Get (TypedArrayInstances.dispatch s cb)
    h (address .prototype e) k target 2 (.normal (.object bufferId),h)

def source (e : Element) (n : Nat) := (config e n).record (live e n)
def gone (e : Element) (n : Nat) := (config e n).record (capacity (.detached none))

structure Donor (e : Element) (n : Count) : Prop where
  prepared : Init e n
  ready : TypedArraySetup.Built (.direct (size n)) e .passthrough
  live : (source e (size n)).length = some (size n)
  read : captured e (size n)
  transfer : Transfer (bytesOf e (size n))
  retained : TypedArraySetup.Detached (config e (size n)) (bytesOf e (size n))
  entry : Enter (some 10) (.object targetId) (.ok (.input targetId))
  emptyBefore : Path (source e (size n)) e (.cloned (size n))
  invalid : ∀ dest, Path (gone e (size n)) dest .invalid
  thrown : ∀ dest id, Route.reply dest id (plan (gone e (size n)) dest) = .typeError

theorem donor {n : Count} (small : size n ≤ 4096) (e : Element) : Donor e n := by
  have created := SmTypedSet.built e small
  have bounded : bytesOf e (size n) ≤ 65536 :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) created.made.size
  have detach := TypedArraySetup.detach (config e (size n)) (bytesOf e (size n))
  have invalid (dest : Element) : Path (gone e (size n)) dest .invalid := .invalid rfl
  exact ⟨init small _,created.made,created.available,TypedArrayStates.inherited_getter detach.readBuffer,
    moved bounded,detach,.object,.cloned created.available rfl,invalid,
    fun dest id => by rw [TypedArrays.Copy.plan_iff.mpr (invalid dest)];rfl⟩

end JsProof.Test262.SmTypedEmpty
