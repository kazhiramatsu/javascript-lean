import JModelArraySearchWalk

/-!
The entire search and its decomposition agree for every fuel level.
On ordinary sparse receivers a successful fast run has exactly this
same outcome. Keep the positive fast-run requirement of those profiles.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.SearchWalk
open Flow Objects.ArraySearch
variable {S : Type} {ops : Ops S} {h t : Objects.Heap S} {r : Objects.ArraySearch.Request}
  {tr : Trail S} {fuel : Nat} {v : Objects.Value}

def Start (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySearch.Request)
    (a : Objects.Completion (Query S)) (t : Objects.Heap S) :=
  VM.Trace Linear.expansion
    (VM.start (IndexSearch.prepare (ArrayMethods.search ops) ops r) h) (VM.start (.done a) t)

theorem start_iff {a : Objects.Completion (Query S)} :
    Start ops h r a t ↔ prepare ops h r = some (a,t) :=
  Effect.Implements.trace (IndexSearch.prepare_iff (ArrayMethods.search_ok _) _)

def Course (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySearch.Request) (tr : Trail S) :=
  (Start ops h r .typeError tr.heap ∧ tr.result = .typeError ∧ tr.keys = []) ∨
  (∃ e, Start ops h r (.throwValue e) tr.heap ∧ tr.result = .throwValue e ∧ tr.keys = []) ∨
  ∃ q t, Start ops h r (.normal q) t ∧ Journey q t 0 tr

theorem course_iff : Course ops h r tr ↔ Searches ops h r tr := by
  constructor
  · obtain ⟨v,t,xs⟩ := tr
    intro hit
    dsimp only [Course] at hit
    rcases hit with ⟨start,rfl,rfl⟩ | ⟨e,start,rfl,rfl⟩ | ⟨q,u,start,steps⟩
    · exact .typeError (start_iff.mp start)
    · exact .thrown (start_iff.mp start)
    · exact .ready (start_iff.mp start) (journey_iff.mp steps)
  · intro run
    cases run with
    | typeError hit => exact .inl ⟨start_iff.mpr hit,rfl,rfl⟩
    | thrown hit => exact .inr (.inl ⟨_,start_iff.mpr hit,rfl,rfl⟩)
    | ready hit visits => exact .inr (.inr ⟨_,_,start_iff.mpr hit,extend visits⟩)

def Replay (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySearch.Request) (tr : Trail S) :=
  Course ops h r tr ∧
  ∀ fuel actual z, VM.Trace Linear.expansion
      (VM.start (IndexSearch.run (ArrayMethods.search ops) ops r fuel) h)
      (VM.start (.done actual) z) ↔ actual = tr ∧ z = tr.heap ∧ tr.keys.length ≤ fuel

theorem replay_iff : Replay ops h r tr ↔ Searches ops h r tr := by
  constructor
  · exact fun ok => course_iff.mp ok.1
  · intro run
    refine ⟨course_iff.mpr run,?_⟩
    intro fuel actual z
    rw [IndexSearch.visits (ArrayMethods.search_ok _)]
    constructor
    · rintro ⟨exec,limit,rfl⟩
      cases run.deterministic exec
      exact ⟨rfl,rfl,limit⟩
    · rintro ⟨rfl,rfl,limit⟩
      exact ⟨run,limit,rfl⟩

theorem budget (ok : Replay ops h r tr) :
    VM.Trace Linear.expansion
      (VM.start (IndexSearch.run (ArrayMethods.search ops) ops r fuel) h)
      (VM.start (.done tr) tr.heap) ↔ tr.keys.length ≤ fuel :=
  (ok.2 ..).trans ⟨fun hit => hit.2.2,fun limit => ⟨rfl,rfl,limit⟩⟩

def Normal (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySearch.Request)
    (v : Objects.Value) (t : Objects.Heap S) :=
  ∃ tr k q u, Replay ops h r tr ∧ tr.result = .normal k ∧ tr.heap = t ∧
    Start ops h r (.normal q) u ∧ q.method = r.method ∧ q.needle = r.needle ∧
    Journey q u 0 tr ∧ Gap.Position q u t k ∧ v = answer r.method k

theorem normal_iff : Normal ops h r v t ↔ Gap.Replayed ops h r (.normal v,t) := by
  constructor
  · rintro ⟨tr,k,q,u,all,result,heap,_,_,_,_,_,rfl⟩
    refine ⟨tr,replay_iff.mp all,?_⟩
    rw [result,heap]; rfl
  · rintro ⟨tr,exec,out⟩
    have all := replay_iff.mpr exec
    cases exec with
    | typeError | thrown => cases out
    | @ready start q tr prep visits =>
      obtain ⟨_,method,needle⟩ := Gap.ready_ops prep
      cases status : tr.result with
      | throwValue | typeError => rw [status] at out; cases out
      | normal k =>
        rw [status] at out
        cases out
        refine ⟨tr,k,q,start,all,status,rfl,start_iff.mpr prep,method,needle,extend visits,?_,rfl⟩
        cases k with
        | none => exact .absent (visits.miss status)
        | some =>
          obtain ⟨_,_,_,prior,inside,slot,bound,read,hit⟩ := visits.first status
          exact .hit prior inside slot bound read hit

def Sparse (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArraySearch.Request)
    (v : Objects.Value) (t : Objects.Heap S) :=
  Gap.run ops h r = some (.normal v,t) ∧ Normal ops h r v t

theorem sparse_iff (plain : Gap.Plain ops) :
    Sparse ops h r v t ↔ (Gap.run ops h r).isSome = true ∧ Gap.Replayed ops h r (.normal v,t) := by
  constructor
  · rintro ⟨hit,seen⟩
    exact ⟨by rw [hit]; rfl,normal_iff.mp seen⟩
  · rintro ⟨hit,seen⟩
    refine ⟨?_,normal_iff.mpr seen⟩
    cases fast : Gap.run ops h r with
    | none => rw [fast] at hit; cases hit
    | some value => exact congrArg some (Gap.agreement (Gap.run_sound plain fast) seen)

theorem arbitrary_plan (plain : Gap.Plain ops) (ok : Normal ops h r v t)
    (plan : Query S → Objects.Heap S → List Nat) {out : Objects.Outcome S Objects.Value}
    (fast : Gap.runWith plan ops h r = some out) : out = (.normal v,t) :=
  Gap.agreement (Gap.run_sound plain fast) (normal_iff.mp ok)

end JsProof.JSCert.Registered.SearchWalk
