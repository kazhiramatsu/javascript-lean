import JModelAccessorEdgeGetter

/-! Non-enumeration is tested on an existing accessor. Deletion acts
on the holder, leaving the snapshot and method objects untouched. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AccessorEdge
open Objects (Heap ObjectId Object Descriptor Key Calls)
open Test262
open Test262.AccessorSurface
variable {s : Slot} {h t u : Heap Unit} {i j : ObjectId} {k : Key}
open Test262.PropertyComposition (nonEnumerable remove remove_iff missing missing_iff)

theorem hidden (cap : Captured s h j) :
    ¬ Properties.Enumerates h 1 s.key ↔ Executes (nonEnumerable 1 s.key) h h := by
  have snap := captured.mpr cap
  constructor
  · intro _
    apply executes.mpr
    intro e
    rw [nonEnumerable,Flow.ObjectEffect.inspect_iff,snap.holder]
    change (match s.holder.own s.key with | none => false | some d => !d.enumerable) = true ∧ _
    rw [snap.own]
    exact ⟨rfl,rfl⟩
  · exact fun _ => getter_hidden snap.holder snap.own

def Inspection (s : Slot) (write : Bool) :=
  ∃ h j, Captured s h j ∧ Executes (nonEnumerable 1 s.key) h h ∧
    (write = true → Species s h) ∧
    ∃ t, Executes (remove 1 s.key) h t ∧ Executes (missing 1 s.key) t t ∧
      t = h.setNode 1 (s.holder.erase s.key) ∧ t.node j = h.node j ∧ t.node 2 = h.node 2

theorem inspect {write : Bool} : Observed s write ↔ Inspection s write := by
  constructor
  · rintro ⟨h,j,snap,no,whenWrite,t,o,deleted,node,miss⟩
    have cap := captured.mp snap
    refine ⟨h,j,cap,(hidden cap).mp no,fun yes => (species cap).mp (whenWrite yes),t,
      executes.mpr (fun _ => remove_iff.mpr deleted),
      executes.mpr (fun _ => missing_iff.mpr ⟨⟨o,node,miss⟩,rfl⟩),?_⟩
    have same := (Properties.delete_present snap.holder snap.own rfl).1
    cases Option.some.inj (deleted.symm.trans same)
    exact ⟨rfl,Objects.Heap.node_setNode_other h cap.freshHolder _,
      Objects.Heap.node_setNode_other h (by decide) _⟩
  · rintro ⟨h,j,cap,no,whenWrite,t,removed,gone,_⟩
    obtain ⟨⟨o,node,miss⟩,_⟩ := missing_iff.mp (executes.mp gone quiet)
    exact ⟨h,j,captured.mpr cap,(hidden cap).mpr no,
      fun yes => (species cap).mpr (whenWrite yes),t,o,remove_iff.mp (executes.mp removed quiet),
      node,miss⟩

end JsProof.JSCert.Registered.AccessorEdge
