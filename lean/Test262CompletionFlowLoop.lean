import Test262CompletionFlowSyntax

/-!
LoopEvaluation for the admitted counted and pre-test loops. The
budget counts test rounds including the terminal false test. Failure to
finish in the available budget yields none. A relational execution fixes
the required budget, terminal completion and all observable state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

def stop (c : Completion) (v : Scalar) : Completion :=
  (c.fill (some v)).finishBreak

def carry (c : Completion) (v : Scalar) : Scalar := c.value.getD v

theorem normal_continue {c : Completion} {v : Scalar} (emptySlot : c.value = none) :
    carry c v = v := by rw [carry,emptySlot]; rfl

theorem stop_unlabeled (v : Scalar) (out : Option Scalar) :
    stop ⟨.stop none,out⟩ v = returned (out.getD v) := by cases out <;> rfl

theorem stop_outer (v : Scalar) (name : String) (out : Option Scalar) :
    stop ⟨.next (some name),out⟩ v =
      ⟨.next (some name),some (out.getD v)⟩ := by cases out <;> rfl

/-- The post-test expression is the literal false. Observe it only
for a normal or a matching continue exit. -/
def doOnce (labels : List String) (body : Action) : Action := fun s => do
  let (c,t) ← body s
  if c.proceed labels then pure (returned c.asValue,t.emit (.test false))
  else pure (stop c .undef,t)

theorem once_exit {s t c} {body : Action} {labels : List String}
    (result : body s = some (c,t)) (abrupt : c.proceed labels = false) :
    doOnce labels body s = some (stop c .undef,t) := by
  rw [doOnce,result]
  dsimp only [Option.bind,Option.bind_eq_bind]
  rw [abrupt]
  rfl

theorem once_resume {s t c} {body : Action} {labels : List String}
    (result : body s = some (c,t)) (again : c.proceed labels = true) :
    doOnce labels body s = some (returned c.asValue,t.emit (.test false)) := by
  rw [doOnce,result]
  dsimp only [Option.bind,Option.bind_eq_bind]
  rw [again]
  rfl

inductive Edge where
  | leave (result : Completion) (after : State)
  | more (next : Scalar) (after : State)

structure Loop where
  test : Condition
  body : Action
  update : Mutation
  labels : List String := []

def Loop.round (p : Loop) (previous : Scalar) (s : State) : Option Edge := do
  let (b,t) ← p.test.run s
  let tested := t.emit (.test b)
  if b then
    let (c,u) ← p.body tested
    if c.proceed p.labels then pure (.more (carry c previous) (← p.update.run u))
    else pure (.leave (stop c previous) u)
  else pure (.leave (returned previous) tested)

def Loop.run (p : Loop) : Nat → Scalar → Action
  | 0,_,_ => none
  | n+1,v,s => do
    match ← p.round v s with
    | .leave c t => pure (c,t)
    | .more u t => p.run n u t

inductive Iterations (p : Loop) :
    Scalar → State → Nat → Completion → State → Prop
  | endAt : p.round v s = some (.leave c t) → Iterations p v s 1 c t
  | next : p.round v s = some (.more u t) → Iterations p u t n c r →
      Iterations p v s (n+1) c r

variable {p : Loop} {s t u : State} {n : Nat} {v : Scalar} {c : Completion}

theorem false_test (test : p.test.run s = some (false,t)) (v : Scalar) :
    p.round v s = some (.leave (returned v) (t.emit (.test false))) := by
  rw [Loop.round,test]
  rfl

theorem abrupt_test (test : p.test.run s = some (true,t))
    (body : p.body (t.emit (.test true)) = some (c,u))
    (exit : c.proceed p.labels = false) (v : Scalar) :
    p.round v s = some (.leave (stop c v) u) := by
  rw [Loop.round,test]
  dsimp only [Option.bind_eq_bind,Option.bind,ite_eq_left rfl]
  rw [body]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [exit]
  rfl

theorem continued_test {r} (test : p.test.run s = some (true,t))
    (body : p.body (t.emit (.test true)) = some (c,u))
    (resume : c.proceed p.labels = true) (update : p.update.run u = some r) (v : Scalar) :
    p.round v s = some (.more (carry c v) r) := by
  rw [Loop.round,test]
  dsimp only [Option.bind_eq_bind,Option.bind,ite_eq_left rfl]
  rw [body]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [resume,update]
  rfl

theorem Iterations.replay (run : Iterations p v s n c t) (extra : Nat) :
    p.run (n+extra) v s = some (c,t) := by
  induction run with
  | endAt last =>
    rw [Nat.add_comm,Loop.run,last]
    rfl
  | next step _ ih =>
    rw [Nat.succ_add,Loop.run,step]
    exact ih

theorem run_iff :
    p.run n v s = some (c,t) ↔ ∃ need, Iterations p v s need c t ∧ need ≤ n := by
  constructor
  · intro ok
    induction n generalizing v s with
    | zero => cases ok
    | succ n ih =>
      rw [Loop.run] at ok
      obtain ⟨edge,hit,ok⟩ := unpack ok
      cases edge with
      | leave x r =>
        cases ok
        exact ⟨1,.endAt hit,Nat.succ_le_succ (Nat.zero_le _)⟩
      | more next r =>
        obtain ⟨k,h,le⟩ := ih ok
        exact ⟨k+1,.next hit h,Nat.succ_le_succ le⟩
  · rintro ⟨need,run,le⟩
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact run.replay extra

theorem Iterations.unique (first : Iterations p v s n c t) {m d r}
    (second : Iterations p v s m d r) : n = m ∧ c = d ∧ t = r := by
  induction first generalizing m d r with
  | endAt a =>
    cases second with
    | endAt b =>
      cases Option.some.inj (a.symm.trans b)
      exact ⟨rfl,rfl,rfl⟩
    | next b _ => cases Option.some.inj (a.symm.trans b)
  | next a _ ih =>
    cases second with
    | endAt b => cases Option.some.inj (a.symm.trans b)
    | next b tail =>
      cases Option.some.inj (a.symm.trans b)
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

theorem Iterations.budget (run : Iterations p v s n c t) (fuel : Nat) :
    (∃ out, p.run fuel v s = some out) ↔ n ≤ fuel := by
  constructor
  · rintro ⟨⟨x,r⟩,ok⟩
    obtain ⟨k,other,le⟩ := run_iff.mp ok
    rw [(run.unique other).1]
    exact le
  · exact fun le => ⟨_,run_iff.mpr ⟨n,run,le⟩⟩

end JsProof.Test262.Completions.Flow
