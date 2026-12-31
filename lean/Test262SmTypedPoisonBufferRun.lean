import Test262SmTypedPoisonBufferPreserve
import Test262SmTypedOffsetRead

/-!
The direct length constructor initializes the ordinary view. A pinned shared wrapper copies its zero-valued cells before installing the poison getter. The postcondition distinguishes an actual ordinary read from all numeric reads on that same view after sorting.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoisonBuffer
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)
open SmTypedSet (config live bytesOf)
open FunctionNew (Store deny)
open TypedArrayIndex (Classified fetch)
open Values (Text)
open GeneratorMeta (fn hidden ascii)


open TypedArraySetup (Request)
open SmTypedSeries (view)
open SmTypedOffset (Allocation baseId supplied allocated)

structure Built (c : Ctor) (n : Nat) : Prop where
  direct : TypedArraySetup.Built (.direct n) c.element .passthrough
  temporary : Width c.element n false
  allocated : SmTypedAcross.Instantiated c
  shared : c.shared = true → Allocation c n 0 n targetId bufferId (supplied c)
  verified : c.shared = true → HarnessSelf.equal (.object (view c.element n).view.buffer)
    (.object bufferId) = true
  contents : ∀ le, SmTypedAcross.Result
    (SmTypedOffset.view c.element n 0 n (baseId c targetId) (supplied c))
    (view c.element n) c.shared (blank n) le zeros zeros
  size : (view c.element n).length = some n
  entered : TypedSort.Opens .omitted (config c.element n) (bytesOf c.element n)

variable {c : Ctor} {n : Nat}

theorem construct (ok : Numeric c.element) (small : n ≤ 1024) (fits : Fits c.element n) :
    Built c n := by
  have safe := Nat.le_trans small (by decide : 1024 ≤ 4096)
  have plain := SmTypedSet.built c.element safe
  have wrapper := allocated c ok n 0 n targetId bufferId (supplied c) fits safe safe
    (Nat.zero_mod _) (Nat.zero_add _ ▸ Nat.le_refl _)
    (fun share => by rw [supplied,share];decide) (fun base => by rw [supplied,base];rfl)
  have size : (Request.direct n).ok c.element = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true safe,rfl⟩
  exact ⟨plain.made,wrapper.original,wrapper.function,fun _ => wrapper,
    fun yes => (wrapper.wrapped yes).2.2.2,wrapper.cells,plain.available,
    TypedSort.opens _ (TypedArraySetup.in_bounds size .passthrough)⟩

structure Row (n : Nat) (message : Text) (c : Ctor) : Prop where
  created : Built c n
  defined : Installed
  returns : ∀ le, ∃ t,
    Complete (view c.element n) n le [] t ∧
    ∀ pick, Admits pick t →
      let a := TypedSort.snap (view c.element n) le t pick
      fetch (trap message) a installed slot target 3 =
        some (.throwValue (.object installed.nodes.length),
          (installed.allocate (SmTypedClone.thrown message)).2) ∧
      ∀ i, i < n → fetch (trap message) a installed (Assign.indexKey i) target 3 =
        some (.normal (.primitive (cell 0)),installed)

theorem row (mem : c ∈ roster .any) (small : n ≤ 1024) (fit : Fits c.element n) (m : Text) :
    Row n m c := by
  have kind := SmTypedDense.numeric _ (numeric mem).2
  have built := construct kind small fit
  refine ⟨built,defined,?_⟩
  intro le
  have ready := SmTypedDense.initial (w:=view c.element n) (le:=le) (h:=[])
    kind small built.size (fun _ u => by cases u) (fun _ _ _ _ => SmTypedDense.zero_read _)
  obtain ⟨t,run⟩ := SmTypedDense.sorted kind ready
  have finished := held run small
  refine ⟨t,finished,?_⟩
  intro pick admits
  exact ⟨wrong_key rfl _,fun _ inside => protected_get finished inside pick admits Unit
    (trap m) installed 3⟩

end JsProof.Test262.SmTypedPoisonBuffer
