import FlowClassRegExpAliasValue

/-! Save the original value before evaluating the right-hand side. Use the
    resulting heap for the actual write, retaining its slot updates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCompileAlias.AliasFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts.StringFlow (V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (checked)
open RegExpRecompile (Machine method optional)
open RegExpRecompile.ChangeFlow (Plan Policy Schedule Session)
variable {m n t : Machine}
open RegExpRecompile.ChangeFlow (read_iff argumentPlan argument_iff argument_again
  apply_iff call_iff respects build build_iff build_again command_iff command_again follows)

def assignment (k : String) (x : Expression) : Plan Unit :=
  (load k).bind fun old => (expression x).bind fun i => place k old i

theorem assignment_iff {k x} :
    Runs machine (assignment k x) m () t ↔ assign m k x = some t := by
  rw [assignment,Runs.bind_iff,assign,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨old,u,first,body⟩
    obtain ⟨current,eq⟩ := load_iff.mp first
    subst u
    obtain ⟨i,w,run,last⟩ := Runs.bind_iff.mp body
    exact ⟨old,current,Assign.bind_some_iff.mpr ⟨(i,w),expression_iff.mp run,
      place_iff.mp last⟩⟩
  rintro ⟨old,hit,more⟩
  obtain ⟨⟨i,w⟩,run,write⟩ := Assign.bind_some_iff.mp more
  exact ⟨_,_,load_iff.mpr ⟨hit,rfl⟩,.bind (expression_iff.mpr run) (place_iff.mpr write)⟩

theorem assignment_again (eq : Same m n) {k x} (seen : Assigned m k x t) :
    ∃ u, Runs machine (assignment k x) n () u ∧ Same t u := by
  obtain ⟨old,i,_,hit,ran,put⟩ := seen
  obtain ⟨_,rhs,kept⟩ := expression_again eq ran
  obtain ⟨_,write,last⟩ :=
    RegExpRecompile.ChangeFlow.heap_again kept (placed_iff.mpr put)
  exact ⟨_,.bind (load_iff.mpr ⟨current_iff.mpr (move eq hit),rfl⟩)
    (.bind rhs write),last⟩

theorem unchanged_other {k x} (ran : Runs machine (assignment k x) m () t) :
    ∃ old i w, Current m k old ∧ Runs machine (expression x) m i w ∧
      Put w k old i t ∧ (∀ j, j ≠ globalId → t.heap.node j = w.heap.node j) := by
  obtain ⟨old,u,first,body⟩ := Runs.bind_iff.mp ran
  obtain ⟨current,eq⟩ := load_iff.mp first
  subst u
  obtain ⟨i,w,rhs,last⟩ := Runs.bind_iff.mp body
  have output := placed_iff.mp last
  exact ⟨old,i,w,located current,rhs,output,output.2.2⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
