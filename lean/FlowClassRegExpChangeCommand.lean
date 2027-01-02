import FlowClassRegExpChangeCompare

/-! Check command-specific paths and resolve the current receiver before its
    operation. Each call hands its actual final state to the next command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

def action (policy : Policy) (i : ObjectId) : Action → Plan Unit
  | .position k => positionPlan i k
  | .lock k => protect i (fields k)
  | .compare k x => comparePlan policy i k x
  | .inspect q => inspectPlan i q

theorem action_iff {i a} :
    Runs machine (action .checked i a) m () t ↔ perform m i a = some t := by
  cases a with
  | position => exact positioned_iff
  | lock => exact locked_iff
  | compare => exact compared_iff
  | inspect => exact inspected_iff

theorem effective {i a} (ran : Runs machine (action .observed i a) m () t) :
    Effect m i a t := by
  cases a with
  | position => exact .position (position_iff.mp ran)
  | lock => exact .lock (protect_iff.mp ran)
  | compare => exact .compare (comparison ran)
  | inspect => exact .inspect (inspect_iff.mp ran)

theorem action_again (eq : Same m n) {i a} (hit : Effect m i a t) :
    ∃ u, Runs machine (action .observed i a) n () u ∧ Same t u := by
  cases hit with
  | position seen => exact heap_again eq (position_iff.mpr seen)
  | lock seen => exact heap_again eq (protect_iff.mpr seen)
  | compare seen => exact compare_again eq seen
  | inspect seen => exact inspect_again eq seen

def command (policy : Policy) (name : String) (i : ObjectId) : Command → Plan Unit
  | .invoke p f g => invokePlan name i p f g
  | .action a => (before a.before name i).bind fun _ => action policy i a

theorem command_iff {name i c} :
    Runs machine (command .checked name i c) m () t ↔ step name i m c = some t := by
  cases c with
  | invoke => exact invoke_iff
  | action a =>
    rw [command,Runs.bind_iff,step]
    constructor
    · rintro ⟨_,h,paths,ran⟩
      obtain ⟨⟨calls,ident⟩,eq⟩ := before_iff.mp paths
      subst h
      rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨resolves.mpr calls,checked.mpr ident⟩)]
      exact action_iff.mp ran
    intro hit
    split at hit
    next ok =>
      obtain ⟨calls,ident⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨_,_,before_iff.mpr ⟨⟨resolves.mp calls,checked.mp ident⟩,rfl⟩,action_iff.mpr hit⟩
    next => cases hit

theorem follows {name i c} (ran : Runs machine (command .observed name i c) m () t) :
    Step name i m c t := by
  cases c with
  | invoke => exact .invoke (invoked (invoke_iff.mp ran))
  | action =>
    obtain ⟨_,h,paths,hit⟩ := Runs.bind_iff.mp ran
    obtain ⟨⟨calls,ident⟩,eq⟩ := before_iff.mp paths
    subst h
    exact .action calls ident (effective hit)

theorem command_again (eq : Same m n) {name i c} (hit : Step name i m c t) :
    ∃ u, Runs machine (command .observed name i c) n () u ∧ Same t u := by
  cases hit with
  | invoke seen => exact invoke_again eq seen
  | action calls ident seen =>
    rw [eq.heap] at calls ident
    obtain ⟨_,run,last⟩ := action_again eq seen
    exact ⟨_,.bind (before_iff.mpr ⟨⟨calls,ident⟩,rfl⟩) run,last⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
