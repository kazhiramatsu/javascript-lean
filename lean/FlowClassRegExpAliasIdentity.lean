import FlowClassRegExpAliasAssign

/-! The second variable is read in the post-expression heap. Identity uses
    the receiver address even if the compiled source has changed. -/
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

def compare (x : Expression) (k : String) : Plan Unit :=
  (expression x).bind fun i => (follow k).bind fun j => expectTrue (decide (i = j))

theorem compare_iff {x k} :
    Runs machine (compare x k) m () t ↔ identity m x k = some t := by
  rw [compare,Runs.bind_iff,identity,Option.bind_eq_bind,Assign.bind_some_iff]
  constructor
  · rintro ⟨i,u,first,more⟩
    obtain ⟨j,w,right,last⟩ := Runs.bind_iff.mp more
    obtain ⟨read,eq⟩ := follow_iff.mp right
    subst w
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp last
    exact ⟨_,expression_iff.mp first,Assign.bind_some_iff.mpr
      ⟨_,reference_iff.mpr read,ite_eq_left (of_decide_eq_true same)⟩⟩
  rintro ⟨⟨i,u⟩,first,rest⟩
  obtain ⟨j,right,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next eq =>
    cases done
    exact ⟨_,_,expression_iff.mpr first,.bind (follow_iff.mpr ⟨read right,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true eq,rfl⟩)⟩
  next => cases done

theorem compare_again (eq : Same m n) {x k} (seen : Identical m x k t) :
    ∃ u, Runs machine (compare x k) n () u ∧ Same t u := by
  obtain ⟨i,hit,ref⟩ := seen
  obtain ⟨_,ran,last⟩ := expression_again eq hit
  exact ⟨_,.bind ran (.bind (read_again last ref)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)),last⟩

end JsProof.Test262.RegExpCompileAlias.AliasFlow
