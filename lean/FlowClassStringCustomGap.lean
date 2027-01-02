import FlowClassStringCustomWitness

/-! The old existential contract admits changing a pre-existing object at declaration time. The concrete allocation plan rejects this parsed program. The claim concerns the same program, independent of any uniqueness assumption about tokenization. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open StringScripts (World proto getter)
open StringOverride (initial declare Linked Declared)
open StringOverride.OverrideFlow (allocate)
open Objects.Conversion (valueOfKey)

theorem alternate_declaration {h : World} (x y : Object) :
    let a := (h.allocate x).2
    let b := (h.allocate y).2
    Linked a (declare b).1 (declare b).2.1 (declare b).2.2 := by
  have old := StringOverride.declared (h := (h.allocate y).2) rfl
  refine ⟨?_,old.1.2⟩
  change (h.allocate x).2.node (h.nodes ++ [y]).length = none
  rw [List.length_append]
  have fresh := (h.allocate x).2.allocate_fresh {}
  change (h.allocate x).2.node (h.nodes ++ [x]).length = none at fresh
  rw [List.length_append] at fresh
  exact fresh

def proposed (o : Object) : Candidate :=
  let d := declare (initial.allocate o).2
  ⟨d.1,d.2.1,d.2.2⟩

theorem rejects_declaration :
    let h := (initial.allocate (proto 0)).2
    let p := proposed {}
    Linked h p.fn p.parent p.heap ∧ ¬ Declared h p.fn p.parent p.heap := by
  refine ⟨alternate_declaration (h := initial) (proto 0) {},?_⟩
  intro bad
  have same := congrArg (fun z => ((z.2.2.node 38).bind Object.prototype)) bad.2
  change some 0 = (none : Option ObjectId) at same
  cases same

theorem alternate_trace {o u} (ok : alternate o = some u) :
    Trace {updates := [proposed o]} exampleProgram u := by
  obtain ⟨f,install,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,called,seen⟩ := Assign.bind_some_iff.mp rest
  refine trace_iff.mpr ⟨(initial.allocate (proto 0)).1,f,c,t,?_,StringHint.applied called,
    observed called seen⟩
  obtain ⟨w,wrote,tail⟩ := Assign.bind_some_iff.mp install
  cases tail
  refine .bind (build_iff.mpr (.literal rfl (initial.allocate_fresh (proto 0)) .done))
    (.bind (.bind (field_iff.mpr ?_) .done) .done)
  exact ⟨_,_,_,w,boundary_iff.mpr ⟨alternate_declaration (h := initial) (proto 0) o,rfl,rfl,rfl⟩,
    Strings.Member.write_iff.mp wrote,rfl⟩

theorem discrepancy : parsedBody exampleBody = some exampleProgram ∧
    LinkedRun exampleProgram ∧ ¬ Verified exampleProgram ∧ ¬ Complete exampleProgram := by
  have yes : LinkedRun exampleProgram := by
    cases eq : alternate {} with
    | none =>
      have some := example_alternate
      rw [eq] at some
      cases some
    | some w => exact ⟨_,w,alternate_trace eq⟩
  have no : ¬ Verified exampleProgram :=
    fun proof => Bool.noConfusion (example_original.symm.trans (check_iff.mpr proof))
  exact ⟨example_parsed,yes,no,fun run => no (complete_iff.mp run)⟩

end JsProof.Test262.StringCustom.CustomFlow
