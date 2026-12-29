import Test262TypedImmutableDefineSyntax
import Test262TypedImmutableGate

/-!
The first loop copies a subset of the current data descriptor.
The second loop skips unchanged and overlapping masks. Its replacements
use SameValue, never a typed-array element conversion. In particular
neither the string "0" nor negative zero is the stored numeric zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open Objects.Properties (validate)
open TypedArrayResize (format)

structure Mask where
  value : Bool
  config : Bool
  listed : Bool
  write : Bool

inductive Edit where
  | keep | text | negative

structure Change where
  value : Edit
  config : Bool
  listed : Bool
  write : Bool

def unchanged : Change := ⟨.keep,false,false,false⟩

def Edit.alters : Edit → Bool
  | .keep => false
  | _ => true

def Change.touch (d : Change) : Bool :=
  d.value.alters || d.config || d.listed || d.write

def Change.overlap (m : Mask) (d : Change) : Bool :=
  (m.value && d.value.alters) || (m.config && d.config) ||
    (m.listed && d.listed) || (m.write && d.write)

def bits := [false,true]

def copies : List Mask := bits.flatMap fun v =>
  bits.flatMap fun c => bits.flatMap fun e => bits.map fun w => ⟨v,c,e,w⟩

def changes : List Change := [Edit.keep,.text,.negative].flatMap fun v =>
  bits.flatMap fun c => bits.flatMap fun e => bits.map fun w => ⟨v,c,e,w⟩

def denied (m : Mask) := changes.filter fun d => d.touch && !d.overlap m

def failures : List (Mask × Change) := copies.flatMap fun m => (denied m).map fun d => (m,d)

theorem counts : copies.length = 16 ∧ changes.length = 24 ∧ failures.length = 92 :=
  ⟨by rfl,by rfl,by rfl⟩

def zero (big : Bool) : V :=
  .primitive (if big then .big 0 else .number .posZero)

theorem zero_value (e : Element) :
    Objects.Value.primitive (scalar e 0) = zero (format e).big := by
  unfold scalar zero
  cases (format e).big <;> rfl

def attr (old copy change : Bool) : Option Bool :=
  if change then some (!old) else if copy then some old else none

def Edit.pick (x : V) (s : Text) : Edit → V
  | .keep => x
  | .text => .primitive (.text s)
  | .negative => .primitive (.number .negZero)

def edited (m : Mask) (d : Change) (big : Bool) (s : Text) : Fields :=
  { value := if d.value.alters || m.value then some (d.value.pick (zero big) s) else none
    configurable := attr false m.config d.config
    enumerable := attr true m.listed d.listed
    writable := attr false m.write d.write }

theorem valid_fields (m : Mask) (d : Change) (b : Bool) (s : Text) :
    (edited m d b s).valid = true := by
  change (!((edited m d b s).data && false)) = true
  cases (edited m d b s).data <;> rfl

theorem restore (a b c : Bool) : (attr a b c).getD a = if c then !a else a := by
  cases c <;> cases b <;> rfl

theorem restore_value (x : V) (q : Text) (v : Edit) (c : Bool) :
    (if v.alters || c then some (v.pick x q) else none).getD x = v.pick x q := by
  cases v <;> cases c <;> rfl

theorem merge (m : Mask) (d : Change) (b : Bool) (s : Text) :
    (edited m d b s).merge (frozen (zero b)) =
      .data (d.value.pick (zero b) s) d.write (!d.listed) d.config := by
  change Descriptor.data
    ((if d.value.alters || m.value then some (d.value.pick (zero b) s) else none).getD (zero b))
    ((attr false m.write d.write).getD false)
    ((attr true m.listed d.listed).getD true)
    ((attr false m.config d.config).getD false) = _
  rw [restore_value,restore,restore,restore]
  cases d.write <;> cases d.listed <;> cases d.config <;> rfl

theorem same_value (v : Edit) (b : Bool) (s : Text) :
    v.pick (zero b) s = zero b ↔ v.alters = false := by
  cases v <;> cases b <;> simp only [Edit.pick,zero,Edit.alters,Bool.false_eq_true,
    Bool.true_eq_false,reduceCtorEq,↓reduceIte, Objects.Value.primitive.injEq,Datum.number.injEq,
    Number.negZero,Number.posZero,Number.signed.injEq,and_true]

theorem unchanged_iff (m : Mask) (d : Change) (b : Bool) (s : Text) :
    (edited m d b s).merge (frozen (zero b)) = frozen (zero b) ↔ d.touch = false := by
  rw [merge, frozen,Descriptor.data.injEq,same_value]
  simp only [Change.touch, Bool.or_eq_false_iff,Bool.not_eq_true']
  exact ⟨fun ⟨v,w,e,c⟩ => ⟨⟨⟨v,c⟩,e⟩,w⟩, fun ⟨⟨⟨v,c⟩,e⟩,w⟩ => ⟨v,w,e,c⟩⟩

theorem result (m : Mask) (d : Change) (b : Bool) (s : Text) :
    validate false (some (frozen (zero b))) (edited m d b s) =
      if d.touch then none else some (frozen (zero b)) := by
  cases t : d.touch with
  | false =>
    exact TypedImmutableIndex.accepted_iff.mpr
      ⟨valid_fields ..,(unchanged_iff ..).mpr t,rfl⟩
  | true =>
    cases h : validate false (some (frozen (zero b))) (edited m d b s) with
    | none => rfl
    | some next =>
      have same := (TypedImmutableIndex.accepted_iff.mp h).2.1
      have := (unchanged_iff ..).mp same
      rw [t] at this
      cases this
end JsProof.Test262.TypedImmutableDefine
