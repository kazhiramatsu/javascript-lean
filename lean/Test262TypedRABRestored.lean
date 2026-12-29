import Test262TypedRABRestoredProof
import Test262TypedGetterObserve
import Test262ForOfResizeScript

/-!
Successful allocation and resize with standard constructors and
intrinsics, in the order of the pinned helper. Covers both byte orders
and both Float16 feature configurations. A length in elements is at
most 4096 here, so all byte counts are exact safe integers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABRestored
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Visits)
open TypedArrayIndex (Snapshot)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrayResize (format)
open IteratorResize (span)
open ForOf.Resize (load scalar conversion)
open Assign (indexKey)

def verify (p : Program) :=
  decide (p.keep < p.length ∧ p.length ≤ p.limit ∧ p.limit ≤ 4096 ∧
    p.length ≤ 10 ∧ p.write.getD 0 ≤ 10)

structure Completed (p : Program) (le : Bool) (e : Element) : Prop where
  width : TypedGetter.Width e
  capacity : p.length * e.bytes ≤ (fresh e p.length p.limit).maximum
  exact : p.limit * e.bytes ≤ 32768
  view : TypedArrays.Region.Constructed (opening e p.length (p.length*e.bytes)) 1 ()
    (.ok (snap e le p.length (fresh e p.length p.limit)).record,())
  actions : match p.write with
    | some v => ∃ b s t u, Contents e le p.length p.limit p.keep v b s t u
    | none => ∃ s t u, Presence e le p.length p.limit p.keep s t u

def Passed (p : Program) :=
  ∀ enabled le, Visits (Completed p le) (ForOf.Resize.constructors enabled)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨cut,room,limit,small,argument⟩ := of_decide_eq_true ok
  intro enabled le
  refine TypedArrayFamily.visits_iff.mpr (fun e _ => ⟨TypedGetter.width e,
    Nat.mul_le_mul_right _ room,?_,new_view (e:=e) (n:=p.length) (b:=fresh e p.length p.limit) le (Nat.le_refl _),?_⟩)
  · exact Nat.mul_le_mul limit (show e.bytes ≤ 8 from by cases e <;> decide)
  · cases write : p.write with
    | none => exact presence small cut room e le
    | some v =>
      rw [write] at argument
      exact contents small cut room argument e le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABRestored
