import Test262SmTypedSetGate
import Test262TypedSortPlan
import Test262IteratorFloatLayout

/-!
A byte history of dense primitive stores induces one TypedArraySetElement per index on a fixed witness. The primitive keys are generated from exact nonnegative Numbers. Readback and data descriptors hold on every admissible byte replay. Explicit string keys additionally require canonical classification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeries
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)

def atLog (w : Witness) (le : Bool) (s : History) : Snapshot :=
  ⟨w,le,DataViews.replay Update.word s⟩

inductive Applied (w : Witness) (le : Bool) :
    Nat → Column → History → History → Prop
  | done : Applied w le i [] s s
  | cons : Valid w (.ofNat i) i →
      (∀ (S : Type) (h : Heap S) hook, ElementWrite hook (fromView (atLog w le s))
        (fromHeap (atLog w le s) h) (.ofNat i) (.primitive d)
        (.normal true,fromHeap (atLog w le u) h)) →
      Applied w le (i+1) ds u t → Applied w le i (d::ds) s t

variable {w : Witness} {le : Bool} {s t : History} {xs ys : Column} {n i : Nat}

theorem valid (size : w.length = some n) (short : n ≤ 2^53) (ok : i < n) :
    Valid w (.ofNat i) i :=
  let exact := IteratorFloat.exact_index (Nat.le_trans (Nat.le_of_lt ok) short)
  ⟨exact.1,exact.2,_,size,ok⟩

theorem applied (size : w.length = some n) (short : n ≤ 2^53)
    (writes : Writes w le i xs ys s t) (range : i+xs.length ≤ n) :
    Applied w le i xs s t := by
  induction writes with
  | nil => exact .done
  | @cons x d word nan y i xs ys s t cast encode _ _ ih =>
    rw [List.length_cons,← Nat.add_assoc, Nat.add_right_comm] at range
    have ok : Valid w (.ofNat i) i :=
      valid size short (Nat.le_trans (Nat.le_add_right _ _) range)
    refine .cons ok ?_ (ih range)
    intro S h hook
    exact .done (.scalar rfl cast) (.hit ok encode)

structure Data (w : Witness) (le : Bool) (xs : Column) (log : History) : Prop where
  length : w.length = some xs.length
  valid : ∀ x ∈ log, x.Valid
  read : ∀ pick, Admits pick log → ∀ i x, atIndex xs i = some x →
      let a := Snapshot.mk w le (DataViews.replay pick log)
      Valid w (.ofNat i) i ∧ a.value i = .primitive x ∧
        a.descriptor (.ofNat i) = some (.fresh (.primitive x))

theorem data (size : w.length = some ys.length) (short : ys.length ≤ 2^53)
    (before : ∀ x ∈ s, x.Valid) (writes : Writes w le 0 xs ys s t) :
    Data w le ys t := by
  refine ⟨size,writes.valid before,?_⟩
  intro pick allowed i x pos
  have ok := valid size short (TypedArrayIndex.in_range.mp ⟨_,pos⟩)
  have read := writes.read allowed pos
  rw [Nat.zero_add] at read
  exact ⟨ok,read,TypedArrayIndex.descriptor_iff.mpr ⟨_,ok,by rw [read]⟩⟩

theorem Data.fetch {j x pick k} (obs : Data w le xs t) (adm : Admits pick t)
    (atJ : atIndex xs j = some x) (name : Classified k (.numeric (.ofNat j))) :
    ∀ (S : Type) call (h : Heap S) fuel,
      TypedArrayIndex.fetch call (Snapshot.mk w le (DataViews.replay pick t)) h k
        (.object w.id) fuel = some (.normal (.primitive x),h) := by
  intro S call h fuel
  have ⟨ok,v,_⟩ := obs.read pick adm j x atJ
  have answer := (TypedArrayIndex.present (a:=Snapshot.mk w le (DataViews.replay pick t))
    name ok h fuel).2.2 call (.object w.id)
  rw [v] at answer
  exact answer

end JsProof.Test262.SmTypedSeries
