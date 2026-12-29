import Test262TypedImmutableGatePrepare

/-!
No conversion, comparison, offset or indexed-get continuation can be
entered after the write check fails. This includes length zero. The
postcondition also gives byte-decoded reads from an independent view
constructed from the expected values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access Method)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open ForOf.Resize (scalar conversion)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open DataViews (Bytes zeros)

abbrev Log := Heap (World × List String)

structure Denied (op : Method) (e : Element) (n : Nat) (w : World) : Prop where
  reason : TypedArrays.Immutable.enter (slots e n) w.load w.locked op (.object 3) =
    .denied .immutable
  aborted : ∀ (h : Log) (body : Witness → Log → Option (Outcome (World × List String) V))
      (offset : ObjectId → TypedArrays.View → Log → Option (Outcome (World × List String) V)),
    TypedArrays.Immutable.perform
      (TypedArrays.Immutable.enter (slots e n) w.load w.locked op (.object 3))
      h body offset = some (.typeError,h)
  readable : (TypedArrays.Immutable.check (slots e n) w.load w.locked .read
    (.object 3)).completion = some (.normal (full e n 1))

structure Rejected (op : Method) (e : Element) (le : Bool) (xs : Column) : Prop where
  result : ∃ w, Prepared e le xs w ∧ Denied op e xs.length w

def Ran (p : Program) (le : Bool) (e : Element) : Prop :=
  ∃ xs, Converted e p.input xs ∧ Converted e p.expected xs ∧
    Rejected p.method e le xs ∧ (∃ h, Built e le xs 2 h) ∧
    (p.method = .sort true → Rejected p.method e le [])

variable {e : Element} {le : Bool} {op : Method} {xs : Column}

theorem rejectWrites (ok : op ≠ .sort false) (exact : xs.all (TypedArrayIndex.exactCell e) = true)
    (small : xs.length ≤ 10) (le : Bool) : Rejected op e le xs := by
  obtain ⟨_,wrote⟩ := build exact small le 0
  obtain ⟨w,bound⟩ := prepare wrote small
  have slot : TypedArrays.read (slots e xs.length) (.object 3) =
      some (3,(full e xs.length 1).view) := rfl
  refine ⟨w,bound,TypedArrays.Immutable.blocked slot bound.protectedBytes ok w.load,
    TypedArrays.Immutable.no_effect slot bound.protectedBytes ok w.load,?_⟩
  rw [TypedArrays.Immutable.read_agrees,bound.valid]

def verify (p : Program) :=
  decide (p.method ≠ .sort false ∧ p.input.length ≤ 10 ∧ p.expected = p.input)
    && p.input.all usable

theorem runs {p : Program} (ok : verify p = true) (le : Bool) (e : Element) : Ran p le e := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨allow,size,same⟩,input⟩ := ok
  have bound : (column e p.input).length ≤ 10 := by rw [column,List.length_map];exact size
  have exact := encodes input e
  refine ⟨column e p.input,converted input e,?_,rejectWrites allow exact bound le,
    build exact bound le 2,fun _ => rejectWrites allow rfl (Nat.zero_le _) le⟩
  rw [same]
  exact converted input e
end JsProof.Test262.TypedImmutableGate
