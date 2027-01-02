import FlowClassStringCastCompare

/-! Bind initializers, reset individual counters and verify the live binding as
    well as the number of recorded updates. No unrelated counter is reset. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringCallback.CallFlow (observeResult observe_iff observes_iff)
open Values (Text)
variable {x y : Frame} {out : StringCallback.Trace}

def count (name : String) (expected : Nat) : ProgramCode Unit :=
  .read fun x => (expectTrue (decide (x.heap.extra.count name = expected))).bind fun _ =>
    .read fun u => expectTrue (decide
      (u.heap.extra.read name = some (.primitive (.number (.ofNat expected)))))

theorem count_iff {k n} : Flow.Runs machine (count k n) x () y ↔
    x.heap.extra.count k = n ∧
    x.heap.extra.read k = some (.primitive (.number (.ofNat n))) ∧ y = x := by
  rw [count,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,hit,more⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp hit
    rw [Flow.Runs.read_iff] at more
    obtain ⟨seen,rfl⟩ := (Confirms.test ..).run.mp more
    exact ⟨of_decide_eq_true eq,of_decide_eq_true seen,rfl⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true a,rfl⟩,
    .read ((Confirms.test ..).run.mpr ⟨decide_eq_true b,rfl⟩)⟩

def statement : Statement → ProgramCode Unit
  | .assign name expr => (loadPlan expr).bind (save name)
  | .zero name => .read fun x => .write (x.zero name) (.done ())
  | .count name value => count name value
  | .run a g => inspect a g

theorem step_iff {s} : Flow.Runs machine (statement s) x () y ↔ Step x s y := by
  constructor
  · intro hit
    cases s with
    | assign =>
      obtain ⟨_,_,init,write⟩ := Flow.Runs.bind_iff.mp hit
      obtain rfl := save_iff.mp write
      exact .assign (loadPlan_iff.mp init) (read_back ..)
    | zero =>
      have eq := Flow.Linear.runs_iff.mp hit
      cases eq
      exact .zero (reset ..) (fun _ ne => others x ne)
    | count =>
      obtain ⟨a,b,rfl⟩ := count_iff.mp hit
      exact .count a b
    | run => exact .run (inspected_iff.mp hit)
  intro action
  cases action with
  | assign init _ => exact .bind (loadPlan_iff.mpr init) (save_iff.mpr rfl)
  | zero => exact .read (.write .done)
  | count a b => exact count_iff.mpr ⟨a,b,rfl⟩
  | run hit => exact inspected_iff.mpr hit

theorem initialized_iff {init v} : load x init = some (v,y) ↔ Initialized x init v y := by
  refine ⟨initialized,?_⟩
  intro ok
  cases ok with
  | datum => rfl
  | object allocated _ _ filled =>
    have got := filled_iff.mpr filled
    rw [Flow.Linear.runs_iff,fill_effect] at got
    obtain ⟨_,done,eq⟩ := Assign.map_some got
    cases eq
    rw [load,allocated]
    dsimp only
    rw [done]
    rfl

theorem exact_step {s} : step x s = some y ↔ Step x s y := by
  refine ⟨stepped,?_⟩
  intro act
  cases act with
  | assign init _ => rw [step,initialized_iff.mpr init];rfl
  | zero => rfl
  | count a b => exact ite_eq_left ⟨a,b⟩
  | run hit => exact compare_iff.mpr hit

end JsProof.Test262.StringCast.CastFlow
