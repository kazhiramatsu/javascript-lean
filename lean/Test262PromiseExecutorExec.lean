import Test262PromiseExecutorQueue

/-!
Each successful row requires the correct exception class, the correct observable checkpoint if present and at least one assertion. Execution stops at the first failed trial. A trial whose method would need unsupported iterator actions cannot produce a successful step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
def Trial.checkpoint (x : Trial) (r : Completion) :=
  match x.expected with
  | none => []
  | some text => [decide (r.state.checkpoint = text)]

def Trial.tests (x : Trial) (r : Completion) : List Bool :=
  if x.catches != r.error.isSome then [false]
  else if x.catches then true :: x.checkpoint r else x.checkpoint r

def Trial.accepted (x : Trial) (r : Completion) : Bool :=
  !(x.tests r).isEmpty && (x.tests r).all id

structure Observed (x : Trial) (r : Completion) : Prop where
  catches : x.catches = r.error.isSome
  text : ∀ s, x.expected = some s → r.state.checkpoint = s
  seen : x.catches = true ∨ x.expected.isSome = true

theorem Trial.observed (x : Trial) (r : Completion) :
    x.accepted r = true ↔ Observed x r := by
  constructor
  · intro ok
    unfold accepted tests at ok
    have matchKind : x.catches = r.error.isSome := by
      cases c : x.catches <;> cases k : r.error.isSome <;> rw [c,k] at ok <;> first | rfl | cases ok
    rw [← matchKind] at ok
    refine ⟨matchKind,?_,?_⟩
    · intro s expected
      unfold checkpoint at ok
      rw [expected] at ok
      cases k : x.catches <;> rw [k] at ok <;>
        change (decide (r.state.checkpoint = s) && true) = true at ok <;>
        rw [Bool.and_true,decide_eq_true_eq] at ok <;> exact ok
    · cases c : x.catches with
      | true => exact .inl rfl
      | false =>
        unfold checkpoint at ok
        cases e : x.expected with
        | some => exact .inr rfl
        | none => rw [c,e] at ok; cases ok
  · intro obs
    unfold accepted tests checkpoint
    rw [← obs.catches]
    cases e : x.expected with
    | some text =>
      rw [obs.text text e]
      cases x.catches <;> change (decide (text = text) && true) = true <;>
        rw [Bool.and_true,decide_eq_true_eq]
    | none =>
      obtain yes | no := obs.seen
      · rw [yes]; rfl
      · rw [e] at no; cases no

def Trial.row (x : Trial) (s : Session) (r : Completion) (events : List Event) : Row :=
  ⟨s.rows.length,r,events,x.tests r⟩

def step (s : Session) (x : Trial) : Option (Bool × Session) := do
  let r := runBody {} x.body
  let events ← route x r
  let t ← s.push (x.row s r events)
  return (x.accepted r,t)

def Checked (s : Session) (x : Trial) (t : Session) : Prop :=
  ∃ r events, Evaluate {} x.body r ∧ route x r = some events ∧
    s.push (x.row s r events) = some t ∧ Observed x r

theorem step_iff (s : Session) (x : Trial) (t : Session) :
    step s x = some (true,t) ↔ Checked s x t := by
  unfold step
  dsimp only
  constructor
  · intro h
    obtain ⟨events,cast,h⟩ := Async.bind_some h
    obtain ⟨u,pushed,h⟩ := Async.bind_some h
    obtain ⟨ok,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_,events,runBody_evaluates _ _,cast,pushed,(x.observed _).mp ok⟩
  · rintro ⟨r,events,exec,cast,pushed,ok⟩
    rw [exec.exec,cast]
    change (s.push _ >>= fun u => some (x.accepted r,u)) = _
    rw [pushed,(x.observed _).mpr ok]
    rfl

def execute (s : Session) : List Trial → Option (Bool × Session)
  | [] => some (true,s)
  | x::xs => do
    let (ok,t) ← step s x
    if ok then execute t xs else return (false,t)

inductive Execution : Session → List Trial → Session → Prop where
  | nil (s) : Execution s [] s
  | cons {s t u x xs} : Checked s x t → Execution t xs u → Execution s (x::xs) u

theorem execute_iff (s u : Session) (xs : List Trial) :
    execute s xs = some (true,u) ↔ Execution s xs u := by
  constructor
  · induction xs generalizing s with
    | nil => intro h; cases h; exact .nil _
    | cons x xs ih =>
      intro h
      rw [execute] at h
      obtain ⟨⟨b,t⟩,one,h⟩ := Async.bind_some h
      cases b with
      | false => cases h
      | true => exact .cons ((step_iff _ _ _).mp one) (ih _ h)
  · intro h
    induction h with
    | nil => rfl
    | cons one _ ih =>
      rw [execute,(step_iff _ _ _).mpr one]
      exact ih

def File.run (f : File) := execute (start f.pending) f.trials

def File.Success (f : File) (last : Session) : Prop :=
  f.trials.isEmpty = false ∧ Execution (start f.pending) f.trials last

def File.check (f : File) :=
  !f.trials.isEmpty && f.run.any Prod.fst

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  have no (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  rw [Bool.and_eq_true,no]
  constructor
  · rintro ⟨seen,ok⟩
    cases e : f.run with
    | none => rw [e] at ok; cases ok
    | some result =>
      obtain ⟨b,s⟩ := result
      rw [e] at ok
      change b = true at ok
      subst b
      exact ⟨s,seen,(execute_iff _ _ _).mp e⟩
  · rintro ⟨last,seen,run⟩
    refine ⟨seen,?_⟩
    unfold File.run
    rw [(execute_iff _ _ _).mpr run]
    rfl

end JsProof.Test262.PromiseExecutor
