import Test262TypedImmutableDefineFields
import ObjectToDescriptor

/-!
Fresh descriptors are created by conditional data writes in source
order. Neither Object.prototype nor any replacement in this script
supplies any of the six fields. Collapse the empty lookup suffix to null.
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

open Objects.Properties (Field Hooks Converts Fetch)

def put (o : Object) (f : Field) (use : Bool) (v : V) : Object :=
  if use then o.put f.key (.fresh v) else o

def copied (m : Mask) (b : Bool) : Object :=
  let o := put {} .value m.value (zero b)
  let o := put o .configurable m.config (flag false)
  let o := put o .enumerable m.listed (flag true)
  put o .writable m.write (flag false)

def bag (m : Mask) (d : Change) (b : Bool) (s : Text) : Object :=
  let o := put (copied m b) .value d.value.alters (d.value.pick (zero b) s)
  let o := put o .configurable d.config (flag true)
  let o := put o .enumerable d.listed (flag false)
  put o .writable d.write (flag true)

def valueOf (d : Fields) : Field → Option V
  | .value => d.value
  | .enumerable => d.enumerable.map flag
  | .configurable => d.configurable.map flag
  | .writable => d.writable.map flag
  | .getter | .setter => none

theorem distinct (p q : Field) : p ≠ q → p.key ≠ q.key := by
  cases p <;> cases q <;> decide

theorem lookup (o : Object) (p : Field) (a : Bool) (v : V) (q : Field) :
    (put o p a v).own q.key =
      if q = p then (if a then some (.fresh v) else o.own q.key) else o.own q.key := by
  by_cases same : q = p
  · subst q
    rw [ite_eq_left (rfl : p = p)]
    cases a
    · rfl
    · exact o.own_put _ _
  · rw [ite_eq_right same]
    cases a
    · rfl
    · exact o.own_put_other (distinct _ _ same) _

theorem plain (o : Object) (f : Field) (a : Bool) (v : V) :
    (put o f a v).prototype = o.prototype := by cases a <;> rfl

variable (m : Mask) (d : Change) (b : Bool) (s : Text)

theorem fields (f : Field) :
    (bag m d b s).own f.key = (valueOf (edited m d b s) f).map Descriptor.fresh := by
  cases f <;> simp only [bag,copied,lookup,valueOf,edited,attr,reduceCtorEq,↓reduceIte]
  · cases d.listed <;> cases m.listed <;> rfl
  · cases d.config <;> cases m.config <;> rfl
  · cases d.value <;> cases m.value <;> rfl
  · cases d.write <;> cases m.write <;> rfl
  · rfl
  · rfl

theorem from_own (f : Field) :
    (bag m d b s).prototype = none ∧
      (bag m d b s).own f.key = (valueOf (edited m d b s) f).map Descriptor.fresh := by
  exact ⟨by simp only [bag,copied,plain],fields m d b s f⟩
end JsProof.Test262.TypedImmutableDefine
