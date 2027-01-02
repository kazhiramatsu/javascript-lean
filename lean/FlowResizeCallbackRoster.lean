import FlowResizeCallbackVisit

/-! Both number domains run the full ordered list. Physical callbacks
are checked for every helper specialization, with duplicate entries in
the source list preserved by Batch.completed_iff. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeClosure
open IteratorResizeCallback
open IteratorResize (written extent)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open TypedArrayResize (format)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {e : Element} {le big derived : Bool} {before after : Block} {c : Case}
  {arg : Objects.ArrayCallback.Invocation} {z : Trail IteratorResizeCallback.State}
open ResizeIteration (Roster roster_iff)
open ForOf.Resize (constructors)
variable {S : Type} {xs : List Case} {start : Objects.Heap S}
  {via : Bool → Batch.Program Case S Case}
  {visit : Case → Bool → Element → Prop}

def Item (via : Bool → Batch.Program Case S Case)
    (visit : Case → Bool → Element → Prop) (c : Case) :=
  (c.view.region.endPos ≤ 4 ∧ c.change.size ≤ 8) ∧
  (∀ big, ∃ z, Batch.Accepted (via big) c z) ∧
  ∀ le enabled, Roster c.view.region (visit c le) (constructors enabled)

def Complete (start : Objects.Heap S) (via : Bool → Batch.Program Case S Case)
    (visit : Case → Bool → Element → Prop) (xs : List Case) :=
  (∀ big, Batch.Completed (via big) xs ((),⟨start,[]⟩)) ∧
  ∀ c ∈ xs, (c.view.region.endPos ≤ 4 ∧ c.change.size ≤ 8) ∧
    ∀ le enabled, Roster c.view.region (visit c le) (constructors enabled)

theorem complete_iff : Complete start via visit xs ↔ ∀ c ∈ xs, Item via visit c := by
  constructor
  · rintro ⟨runs,helper⟩ c pos
    exact ⟨(helper c pos).1,fun big => Batch.completed_iff.mp (runs big) c pos,(helper c pos).2⟩
  · intro all
    exact ⟨fun big => Batch.completed_iff.mpr fun c pos => (all c pos).2.1 big,
      fun c pos => ⟨(all c pos).1,(all c pos).2.2⟩⟩

theorem ordinary_item : Item ordinaryProgram OrdinaryVisit c ↔ Checked c := by
  constructor
  · rintro ⟨setup,ran,helper⟩
    exact ⟨setup,fun big => (exists_congr fun _ => ordinary_accept).mp (ran big),
      fun le f => (roster_iff fun _ => ordinary_visit).mp (helper le f)⟩
  · intro old
    exact ⟨old.setup,fun big => (exists_congr fun _ => ordinary_accept).mpr (old.executes big),
      fun le f => (roster_iff fun _ => ordinary_visit).mpr (old.helper le f)⟩

theorem typed_item : Item typedProgram TypedVisit c ↔ TypedRABCallback.Checked c := by
  constructor
  · rintro ⟨setup,ran,helper⟩
    exact ⟨setup,fun big => (exists_congr fun _ => typed_accept).mp (ran big),
      fun le f => (roster_iff fun _ => typed_visit).mp (helper le f)⟩
  · intro old
    exact ⟨old.setup,fun big => (exists_congr fun _ => typed_accept).mpr (old.executes big),
      fun le f => (roster_iff fun _ => typed_visit).mpr (old.helper le f)⟩

end JsProof.Test262.ResizeClosure
