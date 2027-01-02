import FlowClassRegExpInstallRule
import Test262RegExpSetObserve

/-! All literal languages use the same two conversions, compiler hook and
    installation of lastIndex and flags. Replay retains the caller's scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSetSite.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms effect_of_implements)
open Flow.Effect (Implements)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode)
open StringFlags (Realm Scope)
open RegExpModifier (canEnter proto initial)
open RegExpModifier.ModifierFlow (scopeAfter valid_string)
open RegExpModifier.CompileFlow (instantiate instantiate_effect)
open RegExpContext.ContextFlow (heapCell Plan inspectPlan inspect_effect checked_exec_iff)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Values (Text)
variable {α : Type} {m : Language α}

def createPlan (m : Language α) (x : Literal) := instantiate m.compile x.source

theorem create_iff {x r p i u} :
    Runs machine (createPlan m x) r (p,i) u ↔ createRx m r x = some (p,i,u) := by
  rw [Flow.Linear.runs_iff,createPlan,instantiate_effect,createRx]
  cases canEnter r.heap x.source
  · exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  change (m.compile x.pattern x.flags).map
    (fun p => ((p,(StringFlags.create r x.flags).1),(StringFlags.create r x.flags).2)) = _ ↔ _
  rw [ite_eq_left rfl]
  cases m.compile x.pattern x.flags with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some code =>
    cases StringFlags.create r x.flags with
    | mk j t => constructor <;> intro eq <;> cases eq <;> rfl

theorem permitted {r x p i u} (e : Entered m r x p i u) : canEnter r.heap x.source = true := by
  obtain ⟨_,_,_,pat,opts,_,_⟩ := e.initialized
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,checked.mpr e.prototype⟩,
    Bool.and_eq_true_iff.mpr ⟨valid_string pat,valid_string opts⟩⟩

theorem reconstruct {r s p i u} (e : Entered m r s p i u) (scope : Scope) :
    createRx m {r with scope := scope} s =
      some (p,i,⟨u.heap,scopeAfter scope i s.flags⟩) := by
  obtain ⟨h,fresh,_,_,_,compiled,set⟩ := e.initialized
  have write := Objects.set_iff.mp set
  have overwrite := RegExpConstructor.set_zero r.heap StringFlags.prototype StringScripts.getter 2
  dsimp only at overwrite
  rw [fresh] at overwrite
  have finish := Objects.set_iff.mp overwrite
  rw [finish] at write
  have heap := congrArg Prod.snd (Option.some.inj write)
  have id := congrArg Prod.fst fresh
  dsimp only at heap id
  rw [createRx,ite_eq_left (permitted e),compiled,← heap,← id]
  rfl

end JsProof.Test262.RegExpSetSite.SiteFlow
