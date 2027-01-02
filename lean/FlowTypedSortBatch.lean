import FlowTypedSortOrder
import FlowTypedSetStoreHistory
import FlowTypedTransferDirect
import FlowTypedAnswerBatch

/-! Each series checks the receiver for every parsed row. Retain the
dispatch conditions for all comparator forms, including the ones
not selected in this run, as required by the source contract. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortComposition
open TypedSort
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Admits Update History)
open TypedArrayStates (Layout target targetId)
open Objects.ArraySort (Keyer)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le via : Bool} {n : Nat} {l : Layout} {w : Witness}
  {c : Comparator} {key : Keyer} {xs ys : Column} {s t : Objects.DataViews.History} {r : TypedSort.Row}
open TypedChangeComposition (Inherited)
open TypedArrayBrandComposition (applied)
open TypedColumn (input witness)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedAnswerComposition (each_iff)
open TypedTransferPlans (Direct direct_iff)
variable {b : TypedSort.Batch} {flags : Features} {half : Bool}

def validate (l : Layout) (n : Nat) :=
  let store := l.store (.live n)
  assertResult (Flow.TypedValidation.enter store.slots store.load target)
    (.normal (l.record (.live n)))

def Candidates (l : Layout) (n : Nat) :=
  let store := l.store (.live n)
  Inherited "sort" method.id l ∧
  ∀ c : Comparator, Trace (Flow.Linear.snapshot store (applied (.object method.id) target c.args))
      () none () ∧ TypedArrayBrands.comparatorOK store c.args = true

theorem candidates_iff : (Trace (validate l n) () () () ∧ Candidates l n) ↔ ∀ c, Opens c l n := by
  unfold validate Candidates
  dsimp only
  rw [assert_iff]
  constructor
  · rintro ⟨checked,got,all⟩ x
    exact opened_iff.mp ⟨got,(all x).1,(all x).2,checked⟩
  · intro all
    have start := opened_iff.mpr (all .omitted)
    exact ⟨start.2.2.2,start.1,fun x =>
      ⟨(opened_iff.mpr (all x)).2.1,(opened_iff.mpr (all x)).2.2.1⟩⟩

def start (via : Bool) (e : Element) (f : Factory) (r : TypedSort.Row) :=
  let req := ((input via r.xs).sample e).request
  validate (req.layout e f) (req.capacity e)

def Details (via : Bool) (e : Element) (f : Factory) (le : Bool) (r : TypedSort.Row) :=
  let req := ((input via r.xs).sample e).request
  let w := witness via r.xs e f
  Candidates (req.layout e f) (req.capacity e) ∧ w.id = targetId ∧
  ∃ xs s t, Trace (create via r.xs e f le) () (xs,s) () ∧
    Sorted w le r.mode.first xs r.expected s t (.normal target) ∧
    Again w le r.expected t r.mode.next

theorem invocation_iff :
    (Trace (start via e f r) () () () ∧ Details via e f le r) ↔ Invoke via r e f le := by
  unfold start Details Invoke
  dsimp only
  rw [← and_assoc,candidates_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr create_iff (and_congr sorted_iff again_iff)))

def rows (b : TypedSort.Batch) (f : Factory) (e : Element) :=
  Flow.Series.compile (start b.group.via e f) b.rows

def All (b : TypedSort.Batch) (le : Bool) (f : Factory) (e : Element) :=
  ∀ r ∈ b.rows, Details b.group.via e f le r

theorem rows_iff : (Trace (rows b f e) () () () ∧ All b le f e) ↔
    TypedSpan.Every (fun r => Invoke b.group.via r e f le) b.rows := by
  rw [rows,TypedArrayVisits.each,each_iff]
  exact ⟨fun ⟨a,z⟩ r h => invocation_iff.mp ⟨a r h,z r h⟩,
    fun ok => ⟨fun r h => (invocation_iff.mpr (ok r h)).1,
      fun r h => (invocation_iff.mpr (ok r h)).2⟩⟩

def BatchRun (b : TypedSort.Batch) (flags : Features) (half le : Bool) :=
  b.rows.isEmpty = false ∧ Direct (rows b) (All b le)
    (b.group.elements half) (TypedCtorNew.options b.group.via flags)

theorem batch_iff : BatchRun b flags half le ↔ TypedSort.Checked b flags half le := by
  have check := direct_iff (ok:=fun f e =>
      TypedSpan.Every (fun r => Invoke b.group.via r e f le) b.rows)
    (kinds:=b.group.elements half) (fs:=TypedCtorNew.options b.group.via flags)
    (fun f _ => rows_iff (f:=f))
  exact ⟨fun ⟨present,all⟩ => ⟨present,each_iff.mpr (check.mp all)⟩,
    fun ok => ⟨ok.nonempty,check.mpr (each_iff.mp ok.all)⟩⟩

end JsProof.Test262.TypedSortComposition
