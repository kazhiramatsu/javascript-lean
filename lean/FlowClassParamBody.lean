import FlowClassParamLaunch

/-! Body observations depend on successful value resolution. Numeric
    increments update the selected binding without adding a SameValue event. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def value (x : Input) : Code Observed :=
  (actual x).bind fun d => .done d.view

theorem value_effect (x e) : Reads e (value x) (valueOf e x) := by
  have h := (actual_effect e x).map (k := Item.view)
  rw [itemOf] at h
  rw [value,valueOf]
  cases eq : x.eval e with
  | none => rw [eq] at h; exact h
  | some status => rw [eq] at h; cases status <;> exact h

def compare (a : Assertion) : Code Observed :=
  (value a.left).bind fun x =>
  (value a.right).bind fun y =>
  insist (same x y) (.done x)

theorem compare_effect (a e) : Reads e (compare a) (a.compare e) := by
  rw [compare,Assertion.compare]
  apply (value_effect a.left e).bind
  intro x
  apply (value_effect a.right e).bind
  intro y
  cases same x y <;> rfl

theorem holds_iff {e v} {a : Assertion} : a.compare e = some v ↔ Holds e a v := by
  refine ⟨held,?_⟩
  rintro ⟨l,r⟩
  rw [Assertion.compare,l,r]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [same_iff.mpr (rfl : v = v)]
  rfl

def action : Action → Code (List Event)
  | .check a => (compare a).bind fun v => .done [.same v]
  | .increment x => (bump x).bind fun
    | .value _ => .done []
    | .raised _ => .blocked "abrupt increment in body"

def body := Flow.Batches.compile action

theorem body_iff {e xs es t} :
    Runs machine (body xs) e es t ↔ Ran e xs es t := by
  constructor
  · intro h
    induction xs generalizing e es with
    | nil => cases h; exact .done
    | cons x xs ih =>
      obtain ⟨es,mid,last,step,steps,rfl⟩ := Flow.Batches.cons.mp h
      cases x with
      | check test =>
        obtain ⟨v,u,read,done⟩ := Flow.Runs.bind_iff.mp step
        obtain ⟨holds,rfl⟩ := (Flow.Linear.returning (compare_effect ..)).mp read
        cases done
        exact .asserted (holds_iff.mp holds) (ih steps)
      | increment name =>
        obtain ⟨status,u,run,done⟩ := Flow.Runs.bind_iff.mp step
        rw [Flow.Linear.runs_iff,bumped] at run
        cases status with
        | raised => cases done
        | value => cases done; exact .bumped run (ih steps)
  · intro h
    induction h with
    | done => exact .done
    | asserted test _ ih =>
      exact Flow.Batches.cons.mpr ⟨_,_,_,Flow.Runs.bind_iff.mpr
        ⟨_,_,(Flow.Linear.returning (compare_effect ..)).mpr ⟨holds_iff.mpr test,rfl⟩,.done⟩,ih,rfl⟩
    | bumped step _ ih =>
      rename_i d _
      refine Flow.Batches.cons.mpr ⟨_,_,_,Flow.Runs.bind_iff.mpr ⟨.value d,_,?_,.done⟩,ih,rfl⟩
      rw [Flow.Linear.runs_iff,bumped]
      exact step

theorem joined {xs ys es s t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (body (xs ++ ys)) s)
      (Flow.VM.start (.done es) t) ↔
      ∃ first u last, Ran s xs first u ∧ Ran u ys last t ∧ es = first ++ last := by
  rw [Flow.VM.execution_iff,body,Flow.Batches.append]
  constructor
  · rintro ⟨first,u,last,a,b,eq⟩
    exact ⟨first,u,last,body_iff.mp a,body_iff.mp b,eq⟩
  · rintro ⟨first,u,last,a,b,eq⟩
    exact ⟨first,u,last,body_iff.mpr a,body_iff.mpr b,eq⟩

end JsProof.Test262.Defaults.ParameterFlow
