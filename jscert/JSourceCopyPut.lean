import JSourceCopyLength

/-! Recover the primitive conversion and edit at a successful Put.
    The heap edit log is the very log fed to TypedSetStore.Concrete.
    No detached receiver, failed conversion or skipped edit counts. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (put stored integer numeric)
open TypedSetStore (recordEdit)
open TypedSetGate (isBig)

inductive StringCopy.Scalar (k : Family) (u : Nat) : Datum → Prop where
  | bigint : isBig k = true →
      BigIntConversion.Converted (.primitive (.text [u])) (.value n) →
      Scalar k u (.big n)
  | number : isBig k = false → NumericText.toNumber [u] = some x →
      Scalar k u (.number x)

variable {u : Nat} {v : Datum}

theorem StringCopy.commit (live : h.extra.detached = false)
    (val : StringCopy.Scalar k u v) :
    (ops k len).put h targetId i (.primitive (.text [u])) =
      some (.normal (),recordEdit h ⟨i,v,v⟩) := by
  change put some (isBig k) h targetId i _ = _
  cases val with
  | bigint family parsed => rw [family,integer parsed,stored live rfl]
  | number family parsed => rw [family,numeric parsed,stored live rfl]

theorem StringCopy.recover (live : h.extra.detached = false)
    (set : (ops k len).put h targetId i (.primitive (.text [u])) = some (.normal (),t)) :
    ∃ v, StringCopy.Scalar k u v ∧ t = recordEdit h ⟨i,v,v⟩ := by
  have success : ∃ v, StringCopy.Scalar k u v := by
    change put some (isBig k) h targetId i _ = _ at set
    cases family : isBig k with
    | true =>
      cases parsed : BigIntText.parse [u] with
      | some n =>
        refine ⟨_,.bigint family (n := n) (BigIntConversion.conversion_iff.mp ?_)⟩
        rw [BigIntConversion.toBigInt,BigIntConversion.fromText,parsed]
      | none =>
        have bad := (BigIntConversion.string_error (s := [u])).mp (by
          rw [BigIntConversion.toBigInt,BigIntConversion.fromText,parsed])
        rw [family,TypedSetPrimitive.integer_invalid bad] at set
        cases set
    | false =>
      cases parsed : NumericText.toNumber [u] with
      | some x => exact ⟨_,.number family parsed⟩
      | none =>
        rw [family,put.eq_def,guard,ite_eq_left rfl] at set
        change (TypedArrayWrite.scalar false (.text [u])).bind _ = _ at set
        rw [TypedArrayWrite.scalar,parsed] at set
        cases set
  obtain ⟨v,value⟩ := success
  have same := Option.some.inj (set.symm.trans (StringCopy.commit live value))
  exact ⟨v,value,congrArg Prod.snd same⟩

theorem StringCopy.put_iff (live : h.extra.detached = false) :
    (ops k len).put h targetId i (.primitive (.text [u])) = some (.normal (),t) ↔
      ∃ v, StringCopy.Scalar k u v ∧ t = recordEdit h ⟨i,v,v⟩ := by
  refine ⟨StringCopy.recover live,?_⟩
  rintro ⟨_,value,rfl⟩
  exact StringCopy.commit live value

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.commit
#print axioms JsProof.JSCert.Source.StringCopy.recover
#print axioms JsProof.JSCert.Source.StringCopy.put_iff
