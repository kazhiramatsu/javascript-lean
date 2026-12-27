import Test262AsyncPromiseIterLedger

/-!
Decompose abrupt results into the state produced so far and the reason.
See JSCERT.md for the JSRef if_spec_post analogy. The iterator's Done
bit and the promise rejection continuation use ECMA-262 (2025).
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

inductive Acquired (s : Subject) : Except Failure Iterator → Trace → Prop where
  | throws {e} : s.methodOf = .abrupt e → Acquired s (.error e) [.symbolGet]
  | missing : s.methodOf = .absent → Acquired s (.error .typeError) [.symbolGet]
  | primitive {count v} :
    s.methodOf = .callable count (.primitive v) →
    Acquired s (.error .typeError) ([.symbolGet,.enter] ++ increment count)
  | opened {count it} :
    s.methodOf = .callable count (.object it) →
    Acquired s (.ok it) ([.symbolGet,.enter] ++ increment count ++ [.nextGet])

theorem acquire_iff (s : Subject) (got : Except Failure Iterator) (log : Trace) :
    acquire s = (got,log) ↔ Acquired s got log := by
  constructor
  · intro ok
    unfold acquire at ok
    cases h : s.methodOf <;> rw [h] at ok
    case abrupt => cases ok; exact .throws h
    case absent => cases ok; exact .missing h
    case callable count result =>
      cases result with
      | primitive => cases ok; exact .primitive h
      | object => cases ok; exact .opened h
  · intro relation
    cases relation with
    | throws h | missing h | primitive h | opened h =>
      unfold acquire
      rw [h]

/-- An acquisition error bypasses iteration. A subsequent failing
step preserves both the effects of acquisition and its own prefix.
For a throwing step the Done flag rules out the return method. -/
inductive Prepared (s : Subject) : Attempt → Prop where
  | failed {e log} :
    Acquired s (.error e) log → Prepared s ⟨.error e,.resolveGet :: log⟩
  | stringOrEmpty {items log} :
    Acquired s (.ok (.native items)) log →
    Prepared s ⟨.ok items,(.resolveGet :: log) ++ nativeEvents items⟩
  | stopped {it e log} :
    Acquired s (.ok (.custom it)) log →
    it.step.result = .abrupt e → it.step.finished = true →
    Prepared s ⟨.error e,(.resolveGet :: log) ++ it.step.effects⟩

theorem prepare_iff (s : Subject) (a : Attempt) : prepare s = some a ↔ Prepared s a := by
  constructor
  · intro ok
    unfold prepare at ok
    cases h : acquire s with
    | mk got log =>
      have acquired := (acquire_iff _ _ _).mp h
      rw [h] at ok
      cases got with
      | error => cases ok; exact .failed acquired
      | ok it =>
        cases it with
        | native => cases ok; exact .stringOrEmpty acquired
        | custom it =>
          have failed := (custom_abrupt it).1
          have finished : it.step.finished = true :=
            (step_no_close (input := it.next.advance) failed it.hasReturn).1
          change (match it.step.result with
            | .abrupt r => some (Attempt.mk (.error r) ((Event.resolveGet :: log) ++ it.step.effects ++
                close it.hasReturn it.step.finished))
            | _ => none) = some a at ok
          rw [failed,finished] at ok
          simp only [close,ite_true,List.append_nil] at ok
          cases ok
          exact .stopped acquired failed finished
  · intro relation
    cases relation with
    | failed h => exact acquisition_abrupt ((acquire_iff _ _ _).mpr h)
    | stringOrEmpty h =>
      unfold prepare
      rw [(acquire_iff _ _ _).mpr h]
      rfl
    | @stopped it e log h bad finished =>
      unfold prepare
      rw [(acquire_iff _ _ _).mpr h]
      change (match it.step.result with
        | .abrupt r => some (Attempt.mk (.error r) ((Event.resolveGet :: log) ++ it.step.effects ++
            close it.hasReturn it.step.finished))
        | _ => none) = _
      rw [bad,finished]
      simp only [close,ite_true,List.append_nil]

theorem Prepared.unique {s a b} (x : Prepared s a) (y : Prepared s b) : a = b :=
  Option.some.inj (((prepare_iff _ _).mpr x).symm.trans ((prepare_iff _ _).mpr y))

structure Counters where
  calls : Nat := 0
  returned : Nat := 0
  deriving Repr

def Counters.apply (initial : Counters) (log : Trace) : Counters :=
  ⟨initial.calls + countEvent .increment log, initial.returned + countEvent .returned log⟩

theorem count_append (event : Event) (before after : Trace) :
    countEvent event (before ++ after) = countEvent event before + countEvent event after := by
  induction before with
  | nil => exact (Nat.zero_add _).symm
  | cons e es ih =>
    simp only [List.cons_append,countEvent,ih]
    split
    · rw [Nat.add_right_comm]
    · rfl

theorem Counters.append (initial : Counters) (a b : Trace) :
    initial.apply (a ++ b) = (initial.apply a).apply b := by
  simp only [apply,count_append,Nat.add_assoc]

def Custom.writes (it : Custom) : Nat :=
  it.enter.toNat + it.advance.toNat +
    match it.next with
    | .badValue count => count.toNat
    | _ => 0

theorem custom_effects (it : Custom) (initial : Counters) {a : Attempt}
    (prepared : Prepared (.iterator it) a) :
    a.result = .error .saved ∧
    initial.apply a.effects = ⟨initial.calls + it.writes,initial.returned⟩ ∧
    countEvent .returnGet a.effects = 0 ∧ countEvent .failHost a.effects = 0 := by
  have eq := Option.some.inj (((prepare_iff _ _).mpr prepared).symm.trans (custom_abrupt it).2.2)
  subst a
  obtain ⟨enter,advance,next,ret⟩ := it
  cases enter <;> cases advance <;> cases next
  all_goals first
    | exact ⟨rfl,rfl,rfl,rfl⟩
    | rename_i count; cases count <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseIter
