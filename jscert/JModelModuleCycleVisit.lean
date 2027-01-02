import JModelModuleCycleJob

/-!
Start at the top-level capability and run the depth-first traversal.
Publishing to the first import is subscribed only when the component
stack is empty. Four subsequent jobs resume and fulfill A and C.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleVisit
open Test262 Test262.DynamicCycle
open CycleJob (commit commit_iff next next_iff)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
abbrev Store := DynamicCycle.State
variable {s t : Store} {id : Nat}

def subscribe (s : Store) : Option Store := do
  guard s.stack.isEmpty
  return {s with tasks := ← s.tasks.subscribe 1 (.publish 0)}

def discover : CycleJob.Code Unit :=
  (commit fun _ => boot).bind fun _ =>
    (commit fun u => visit plan 6 u .entry).bind fun _ => commit subscribe

theorem discover_iff : Runs machine discover s () t ↔ first = some t := by
  rw [discover,Flow.Runs.bind_iff,first]
  constructor
  · rintro ⟨⟨⟩,u,start,others⟩
    obtain ⟨⟨⟩,v,dfs,ready⟩ := Flow.Runs.bind_iff.mp others
    have final := commit_iff.mp ready
    have booted := commit_iff.mp start
    have visited := commit_iff.mp dfs
    exact bind_some_iff.mpr ⟨u,booted,bind_some_iff.mpr ⟨v,visited,final⟩⟩
  · intro h
    obtain ⟨u,start,h⟩ := bind_some_iff.mp h
    obtain ⟨v,dfs,h⟩ := bind_some_iff.mp h
    exact ⟨(),u,commit_iff.mpr start,Flow.Runs.bind_iff.mpr
      ⟨(),v,commit_iff.mpr dfs,commit_iff.mpr h⟩⟩

theorem discovered (s : Store) : Runs machine discover s () initial ∧ Traversed initial :=
  ⟨discover_iff.mpr (trace 0).visit,(trace 0).start⟩

def pair (id : Nat) : CycleJob.Code Unit := (next id).bind fun _ => next id

theorem pair_iff : Runs machine (pair id) s () t ↔
    ∃ u, step plan id s = some u ∧ step plan id u = some t := by
  rw [pair,Flow.Runs.bind_iff]
  exact ⟨fun ⟨_,u,l,r⟩ => ⟨u,next_iff.mp l,next_iff.mp r⟩,
    fun ⟨u,l,r⟩ => ⟨(),u,next_iff.mpr l,next_iff.mpr r⟩⟩

def prepare : CycleJob.Code Unit :=
  discover.bind fun _ => (pair 0).bind fun _ => pair 0

theorem prepare_iff : Runs machine prepare s () t ↔ reach = some t := by
  rw [prepare,Flow.Runs.bind_iff,reach]
  constructor
  · rintro ⟨_,a,start,h⟩
    obtain ⟨_,c,first,last⟩ := Flow.Runs.bind_iff.mp h
    obtain ⟨b,resumeA,finishA⟩ := pair_iff.mp first
    obtain ⟨d,resumeC,finishC⟩ := pair_iff.mp last
    exact bind_some_iff.mpr ⟨a,discover_iff.mp start,bind_some_iff.mpr ⟨b,resumeA,
      bind_some_iff.mpr ⟨c,finishA,bind_some_iff.mpr ⟨d,resumeC,finishC⟩⟩⟩⟩
  · intro h
    obtain ⟨a,start,h⟩ := bind_some_iff.mp h
    obtain ⟨b,resumeA,h⟩ := bind_some_iff.mp h
    obtain ⟨c,finishA,h⟩ := bind_some_iff.mp h
    obtain ⟨d,resumeC,finishC⟩ := bind_some_iff.mp h
    exact ⟨(),a,discover_iff.mpr start,Flow.Runs.bind_iff.mpr
      ⟨(),c,pair_iff.mpr ⟨b,resumeA,finishA⟩,pair_iff.mpr ⟨d,resumeC,finishC⟩⟩⟩

theorem waiting (h : Runs machine prepare s () t) :
    t.started = [.a,.c,.b] ∧ t.completed = [.a,.c] ∧ t.rejected = [] ∧
    t.tasks.queue = [(.resume .b 6,zero)] := by
  have eq := Option.some.inj ((prepare_iff.mp h).symm.trans reaches)
  subst t
  exact ⟨rfl,rfl,rfl,(trace 0).startB⟩

end JsProof.JSCert.Registered.CycleVisit
