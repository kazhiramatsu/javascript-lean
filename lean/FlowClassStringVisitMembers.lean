import FlowClassStringVisitField

/-! The field sequence is reusable for both literal definitions and later assignments on the child. The frame at any split includes the heap and method table together. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

abbrev fields (mode : Strings.Member.Mode) (i : ObjectId) := Flow.Series.compile (field mode i)

theorem fields_iff {mode i f ps u} : Runs machine (fields mode i ps) f () u ↔ Installed mode i f ps u := by
  induction ps generalizing f with
  | nil =>
    constructor
    · intro done; cases done; exact .done
    intro done; cases done; exact .done
  | cons p ps ih =>
    rw [fields,Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨fn,t,v,alloc,wrote,rfl⟩ := field_iff.mp head
      have fresh := f.heap.allocate_fresh {}
      rw [alloc] at fresh
      exact .step alloc fresh wrote (ih.mp tail)
    intro ok
    cases ok with
    | step alloc _ wrote tail => exact ⟨_,field_iff.mpr ⟨_,_,_,alloc,wrote,rfl⟩,ih.mpr tail⟩

theorem install_iff {mode i f ps u} : install mode i f ps = some u ↔ Installed mode i f ps u := by
  refine ⟨installed,?_⟩
  intro all
  induction all with
  | done => rfl
  | step alloc _ wrote _ ih =>
    rw [install,alloc]
    exact Assign.bind_some_iff.mpr ⟨_,Strings.Member.write_iff.mpr wrote,ih⟩

theorem append {mode i f ps qs u} :
    Installed mode i f (ps ++ qs) u ↔ ∃ g, Installed mode i f ps g ∧ Installed mode i g qs u := by
  rw [← fields_iff,fields,Flow.Series.append]
  exact ⟨fun ⟨g,one,two⟩ => ⟨g,fields_iff.mp one,fields_iff.mp two⟩,
    fun ⟨g,one,two⟩ => ⟨g,fields_iff.mpr one,fields_iff.mpr two⟩⟩

end JsProof.Test262.StringVisit.VisitFlow
