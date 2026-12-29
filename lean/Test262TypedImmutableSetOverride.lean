import Test262TypedImmutableSetHeap

/-!
Writable overrides stop prototype traversal. Both Reflect.set (if
present) and simple assignment preserve the original unconverted
value. Check readback and property attributes after each write, for
any two supplied texts, either strictness, either optional branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)

inductive Slot where
  | two | three

def Slot.index : Slot → Nat
  | .two => 2
  | .three => 3

def Slot.place (q : Slot) (x y v : V) : V × V :=
  match q with
  | .two => (v,y)
  | .three => (x,v)

def Slot.key (q : Slot) := indexKey q.index

def Observed (k : Key) (v : V) (h t : Heap Column) : Prop :=
  Objects.Set calls h 4 k v (.object 4) 1 (.normal true,t) ∧
  Objects.Get calls t 4 k (.object 4) 1 (.normal v,t) ∧
  ∃ o, t.node 4 = some o ∧ o.own k = some (prop v) ∧ o.prototype = some 3

def Overwrite (reflect strict : Bool) (h t : Heap Column) (q : Slot) (s : Text) : Prop :=
  let v := Objects.Value.primitive (.text s)
  asKey (.primitive (.number (.ofNat q.index))) = some q.key ∧
  (reflect = true → Observed q.key v h t) ∧
  Observed q.key v (if reflect then t else h) t ∧
  Compound.setResult strict (.normal true,t) = (.normal (),t)

theorem checkedWrite (q : Slot) (xs : Column) (x y v : V) :
    let place := q.place x y v
    Observed q.key v (realm xs x y) (realm xs place.1 place.2) := by
  cases q with
  | two => exact ⟨set_iff.mpr rfl,get_iff.mpr rfl,child v y,rfl,rfl,rfl⟩
  | three => exact ⟨set_iff.mpr rfl,get_iff.mpr rfl,child x v,rfl,rfl,rfl⟩

theorem overwritten (q : Slot) (reflect strict : Bool) (xs : Column) (x y : V) (s : Text) :
    let place := q.place x y (.primitive (.text s))
    Overwrite reflect strict (realm xs x y) (realm xs place.1 place.2) q s := by
  refine ⟨?_,fun _ => checkedWrite ..,?_,?_⟩
  · cases q <;> kernel_rfl
  · cases reflect with
    | false => exact checkedWrite ..
    | true =>
      cases q with
      | two => exact checkedWrite .two _ (.primitive (.text s)) _ _
      | three => exact checkedWrite .three _ _ (.primitive (.text s)) _
  · cases strict <;> rfl

inductive Overrides (reflect strict : Bool) (log : Column) : Bool → List Text → Prop where
  | direct : Overrides reflect strict log false []
  | chain : ∀ (x y : Text) (t u v w : Heap Column),
      Overwrite reflect strict (base log) t .two x →
      Overwrite reflect strict t u .two y →
      Overwrite reflect strict u v .three x →
      Overwrite reflect strict v w .three y →
      w = realm log (.primitive (.text y)) (.primitive (.text y)) →
      Overrides reflect strict log true [x,y]

def proper : Bool → List Text → Bool
  | false,[] | true,[_,_] => true
  | _,_ => false

theorem overrides {chain : Bool} {xs : List Text} (ok : proper chain xs = true)
    (reflect strict : Bool) (log : Column) : Overrides reflect strict log chain xs := by
  unfold proper at ok
  split at ok
  · exact .direct
  · rename_i x y
    let a := Objects.Value.primitive (.text x)
    let b := Objects.Value.primitive (.text y)
    exact .chain x y (realm log a .undef) (realm log b .undef)
      (realm log b a) (realm log b b) (overwritten .two _ _ _ .undef .undef x)
      (overwritten .two _ _ _ a .undef y) (overwritten .three _ _ _ b .undef x)
      (overwritten .three _ _ _ b a y) rfl
  · cases ok
end JsProof.Test262.TypedImmutableSet
