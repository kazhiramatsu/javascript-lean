import Test262TypedNaNCompareSyntax
import Test262TypedNaNCopyInputs
import Test262TypedSpan

/-!
The inner loop reads the same unmodified slot three times. Each
read uses the actual numeric key lookup with an unchanged heap. The
same proof applies to the fresh controls and the evolving sample.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open TypedArraySetup (factories)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes Update)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column Cases visits nan_at)

def Method.via : Method → Bool
  | .fill => false
  | _ => true

def Method.element (m : Method) (e : Element) :=
  if m.via then e else Element.float32

def Method.factory (m : Method) (f : Factory) :=
  if m.via then f else Factory.passthrough

def control (m : Method) (e : Element) (f : Factory) :=
  TypedColumn.witness m.via (column 3) (m.element e) (m.factory f)

def Constructed (m : Method) (e : Element) (f : Factory) (le : Bool) (log : History) :=
  Built m.via (column 3) (column 3) (m.element e) (m.factory f) le log

def Tested (w : Witness) (le : Bool) (data : Bytes) (n : Nat) :=
  w.length = some n ∧
  ∀ i, i < n → ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    ∃ x : Number, TypedArrayIndex.fetch call ⟨w,le,data⟩ h (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive (.number x)),h) ∧ x = .nan ∧ (!x.strictEqual x) = true

variable {e : Element} {f : Factory} {flags : Features} {m : Method} {le : Bool}
  {prior log : History} {n : Nat} {w : Witness}

theorem inspected (size : w.length = some n) (small : n ≤ 10)
    {data : Bytes} (seen : ∀ i, i < n → (Snapshot.mk w le data).value i = .primitive nan) :
    Tested w le data n := by
  have indexed : TypedSpan.Indexed w le data (column n) := by
    apply TypedSpan.indexed
    · rw [column,List.length_replicate];exact size
    · rw [column,List.length_replicate];exact small
    · intro i x hit
      have bound := TypedArrayIndex.in_range.mp ⟨x,hit⟩
      rw [column,List.length_replicate] at bound
      rw [nan_at bound] at hit
      cases hit
      exact seen i bound
  exact ⟨size,fun _ inside _ call h fuel =>
    ⟨.nan,indexed _ _ (nan_at inside) _ call h fuel,rfl,rfl⟩⟩

theorem tested (size : w.length = some n) (small : n ≤ 10)
    (writes : Writes w le 0 (column n) (column n) prior log)
    {pick : Encoding} (allowed : Admits pick log) :
    Tested w le (replay pick log) n := by
  apply inspected size small
  intro i hit
  have got := writes.read allowed (nan_at hit)
  rw [Nat.zero_add] at got
  exact got

theorem mutable (seen : f ∈ factories .mutable flags) :
    f ∈ TypedCtorNew.options true ⟨true,true,false⟩ :=
  TypedArraySetup.largest seen

theorem constructed (is : Float e) (seen : f ∈ factories .mutable flags)
    (m : Method) (le : Bool) : ∃ log, Constructed m e f le log := by
  have floating : Float (m.element e) := by
    cases m
    · exact .inr (.inl rfl)
    · exact is
    · exact is
  have legal : TypedColumn.ready m.via (column 3) (m.element e) = true := by
    cases m <;> rfl
  have chosen : m.factory f ∈ TypedCtorNew.options m.via ⟨true,true,false⟩ := by
    cases m
    · exact .head _
    · exact mutable seen
    · exact mutable seen
  exact TypedColumn.built legal (TypedColumn.normalize_iff.mpr (floating.normalized 3))
    (fun _ => rfl) chosen le

theorem control_tested (done : Constructed m e f le log) {pick : Encoding}
    (allowed : Admits pick log) : Tested (control m e f) le (replay pick log) 3 :=
  tested done.size (by decide) done.writes allowed

theorem bounds (m : Method) : m.width ≤ 3 := by cases m <;> decide
end JsProof.Test262.TypedNaNCompare
