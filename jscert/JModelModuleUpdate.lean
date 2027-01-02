import JModelModuleGoalRead
import JModelModuleUpdateEvidence

/-!
Exact three-file witness for the live-update profile. The caller is
read in the selected strictness and both dependencies as modules. The
schedule supplies the provider and consumer states, so those states
are not additional candidates to guess.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.UpdateFile
open Test262 Test262.DynamicUpdate
open UpdateOpen UpdateConsumer UpdateSchedule
open Modules (File)
open Flow (Runs System)
open GoalRead (readAs)
open DynamicArgument (host)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {root a b : File} {q : DynamicUpdate.Program} {p : Provider} {c : Consumer} {out : Snapshot}

theorem parsed_iff :
    Runs sys (readAs (Runtime.tokenize strict) (parse p) root.source) s q s ↔
      Parsed strict p root.source q := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply both
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.source

def Evidence (sys : System W Q R) (s : W) (strict : Bool) (root a b : File)
    (q : DynamicUpdate.Program) (p : Provider) (c : Consumer) (out : Snapshot) :=
  Runs sys (readAs Modules.tokenizeModule (provider a.name) a.source) s p s ∧
  Runs sys (readAs Modules.tokenizeModule (consumer b.name) b.source) s c s ∧
  Runs sys (readAs (Runtime.tokenize strict) (parse p) root.source) s q s ∧
  (p.name = a.name ∧ c.name = b.name ∧ root.name ≠ b.name) ∧
  ((host root.name a).valid a.name = true ∧ (host a.name b).valid b.name = true) ∧
  (Modules.Parse.ascii q.path = some a.name ∧ Modules.Parse.ascii p.path = some b.name) ∧
  Schedule q p c false false out ∧ p.initial ≠ c.argument

theorem completed (h : Evidence sys s strict root a b q p c out) :
    Completed strict root a b ⟨q,p,c,out.first,out.second⟩ := by
  obtain ⟨first,second,source,names,hosts,paths,ran,change⟩ := h
  have accepted := UpdateEvidence.observed ran change
  have active := begun accepted.setup
  exact ⟨parsed_iff.mp source,(GoalRead.read_iff.mp first).1,(GoalRead.read_iff.mp second).1,
    names,hosts,paths,accepted,active,applied active accepted.call,accepted.completed⟩

theorem live (h : Evidence sys s strict root a b q p c out) :
    Member p.db p.name p.field out.first.locals (.scalar q.before) ∧
    Member p.db p.name p.field out.second.first (.scalar q.after) ∧ q.before ≠ q.after ∧
    Member c.db c.name "default" out.second.second (.scalar q.result) ∧
    ∀ loc, loc ≠ p.address → ModuleLive.slot loc out.second.first =
      ModuleLive.slot loc out.first.locals := by
  obtain ⟨pre,post,diff,returned,frame⟩ := (completed h).live
  exact ⟨member_iff.mpr pre,member_iff.mpr post,diff,member_iff.mpr returned,frame⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ root a b q p c out, files = [root,a,b] ∧ Evidence sys s strict root a b q p c out

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicUpdate.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨root,a,b,t,eq,h⟩
    obtain ⟨out,run,_⟩ := h.executions false false
    exact ⟨root,a,b,t.caller,t.start,t.next,out,eq,GoalRead.read_iff.mpr ⟨h.providerRead,rfl⟩,
      GoalRead.read_iff.mpr ⟨h.consumerRead,rfl⟩,parsed_iff.mpr h.source,h.names,h.hostNames,
      h.paths,backward run,h.accepted.changed⟩
  · rintro ⟨root,a,b,q,p,c,out,eq,h⟩
    exact ⟨_,_,_,_,eq,completed h⟩

end JsProof.JSCert.Registered.UpdateFile
