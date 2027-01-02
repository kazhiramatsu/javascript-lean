import JModelModuleReuseRead
import JModelModuleReuseIssue
import JModelModuleReuseObserve

/-!
Two requests share the same passive dependency under the supplied file
host. Connect the exact cache to either fresh promise observations or
the namespace agreement after the Promise.all reactions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ReuseFile
open Test262 Test262.DynamicReuse
open Flow (System Runs)
variable {W Q R : Type} {files : List Modules.File}

def Observe (path : String) (p : Paths) (root : String) (m : Cache) : DynamicReuse.Kind → Prop
  | .identity => ReuseIssue.Distinct path p
  | .sameNamespace => ReuseObserve.AllOrders .script root path m

theorem observe_iff {k path p root m} :
    Observe path p root m k ↔ Kind.Observation path p root m k := by
  cases k with
  | identity => exact ReuseIssue.distinct_iff
  | sameNamespace => exact ReuseObserve.published_iff

def ScriptObservation (sys : System W Q R) (s : W) (k : DynamicReuse.Kind) (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root dep p m, files = [root,dep] ∧
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) k.reader root.source) s p s ∧
    ReuseRead.Cached sys s .script root.name dep m ∧ ReuseIssue.Sent dep.name p ∧
    Observe dep.name p root.name m k

theorem script (sys : System W Q R) (s : W) {k strict} :
    DynamicReuse.Pass k strict files ↔ ScriptObservation sys s k strict files := by
  unfold ScriptObservation
  constructor
  · rintro ⟨root,dep,p,m,eq,h⟩
    exact ⟨root,dep,p,m,eq,ReuseRead.script_iff.mpr h.raw,ReuseRead.cached_iff.mpr h.graph,
      ReuseIssue.sent_iff.mpr h.requests,observe_iff.mpr h.asserts⟩
  · rintro ⟨root,dep,p,m,eq,read,cache,sent,observed⟩
    exact ⟨root,dep,p,m,eq,ReuseRead.script_iff.mp read,ReuseRead.cached_iff.mp cache,
      ReuseIssue.sent_iff.mp sent,observe_iff.mp observed⟩

def GraphObservation (sys : System W Q R) (s : W) (files : List Modules.File) : Prop :=
  ∃ root dep x p m, files = [root,dep] ∧
    ModuleRead.Read sys (Read.imported dep.name) root s (x,p) s ∧
    ReuseRead.Cached sys s (.imported x) root.name dep m ∧ ReuseIssue.Sent dep.name p ∧
    ReuseObserve.AllOrders (.imported x) root.name dep.name m

theorem file (sys : System W Q R) (s : W) :
    DynamicReuse.ModulePass files ↔ GraphObservation sys s files := by
  unfold GraphObservation
  constructor
  · rintro ⟨root,dep,x,p,m,eq,h⟩
    exact ⟨root,dep,x,p,m,eq,ReuseRead.module_iff.mpr h.raw,ReuseRead.cached_iff.mpr h.graph,
      ReuseIssue.sent_iff.mpr h.requests,ReuseObserve.published_iff.mpr h.asserts⟩
  · rintro ⟨root,dep,x,p,m,eq,read,cache,sent,observed⟩
    exact ⟨root,dep,x,p,m,eq,ReuseRead.module_iff.mp read,ReuseRead.cached_iff.mp cache,
      ReuseIssue.sent_iff.mp sent,ReuseObserve.published_iff.mp observed⟩

end JsProof.JSCert.Registered.ReuseFile
