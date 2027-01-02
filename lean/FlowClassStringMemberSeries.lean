import FlowClassStringMemberWrites

/-! Each member evaluation sees the previous object's properties and the sequence of function identities already issued. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMember.MemberFlow
open Objects
open Objects.Strings.Member (Mode Wrote write_iff)
open Flow (Runs)
open Flow.Linear (machine)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap Code)
open StringScripts.StringFlow (fire fires)

def field (mode : Mode) (i : ObjectId) (p : Property) : Code Unit :=
  (evaluate p.init).bind fun v =>
    heap.embed (Flow.MemberWrite.put fire i p.key v mode)

abbrev members (mode : Mode) (i : ObjectId) := Flow.Series.compile (field mode i)

theorem members_iff {mode i f ps u} :
    Runs machine (members mode i ps) f () u ↔ Steps mode i f ps u := by
  induction ps generalizing f with
  | nil =>
    constructor
    · intro done; cases done; exact .done
    intro done; cases done; exact .done
  | cons p ps ih =>
    rw [members,Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨v,t,read,wrote⟩ := Runs.bind_iff.mp head
      obtain ⟨h,hit,rfl⟩ := heap.frame.mp wrote
      exact .step (evaluate_iff.mp read) ((Flow.MemberWrite.put_iff fires).mp hit) (ih.mp tail)
    intro ok
    cases ok with
    | step read wrote tail =>
      exact ⟨_,.bind (evaluate_iff.mpr read)
        (heap.frame.mpr ⟨_,(Flow.MemberWrite.put_iff fires).mpr wrote,rfl⟩),ih.mpr tail⟩

theorem stepped_iff {mode i f ps u} : steps mode i f ps = some u ↔ Steps mode i f ps u := by
  refine ⟨stepped,?_⟩
  intro all
  induction all with
  | done => rfl
  | step read wrote _ ih =>
    rw [steps,evaluated_iff.mpr read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [write_iff.mpr wrote]
    exact ih

end JsProof.Test262.StringMember.MemberFlow
