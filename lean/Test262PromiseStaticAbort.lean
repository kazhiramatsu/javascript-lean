import Test262PromiseStaticSyntax

/-!
Reject primitives and the callable but non-constructible eval. A throwing custom constructor allocates a receiver and a separate error. The optional empty array is evaluated before the call, and the symbol counter is independent of the object counter. These typed abrupt paths never touch the native promise store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open PromiseTry (State Probe abort probe Stopped Recorded verify)
open Values (Text)

def functionTag : Text := [102,117,110,99,116,105,111,110]

def Method.typeOf : Method → Text
  | .group _ | .resolve | .reject | .withResolvers => functionTag

theorem Method.callable (m : Method) : m.typeOf = functionTag := by cases m <;> rfl

def prior : Option Header → List Bool
  | none => []
  | some h => [decide (h.method.typeOf = h.expected)]

theorem prior_iff (h : Header) : (prior (some h)).all id = true ↔ functionTag = h.expected := by
  change (decide (h.method.typeOf = h.expected) && true) = true ↔ _
  rw [Bool.and_true,decide_eq_true_eq,h.method.callable]

def Trial.before (p : Trial) (s : State) : State := if p.array then s.reserve else s

def Trial.run (p : Trial) (s : State) := PromiseTry.probe (p.before s) p.probe

theorem Trial.arguments (p : Trial) (s : State) :
    (p.before s).world.nextObject = s.world.nextObject + (if p.array then 1 else 0) ∧
    (p.before s).world.tasks = s.world.tasks ∧
    (p.before s).world.nextPair = s.world.nextPair ∧
    (p.before s).world.trace = s.world.trace ∧
    (p.before s).saved = s.saved ∧ (p.before s).count = s.count := by
  unfold before
  cases p.array <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def trials (s : State) : List Trial → Bool × State
  | [] => (true,s)
  | p::ps =>
    let (ok,t) := p.run s
    if ok then trials t ps else (false,t)

inductive Observed : State → List Trial → State → Prop where
  | nil (s) : Observed s [] s
  | cons {s t u} {p : Trial} {ps} :
      p.probe.receiver.kind = p.probe.expected →
      Stopped (p.before s) p.probe.receiver (abort (p.before s) p.probe.receiver) →
      p.run s = (true,t) → Observed t ps u → Observed s (p::ps) u

theorem trials_iff (s t : State) (ps : List Trial) :
    trials s ps = (true,t) ↔ Observed s ps t := by
  constructor
  · induction ps generalizing s with
    | nil => intro h; cases h; exact .nil _
    | cons p ps ih =>
      intro h
      rw [trials] at h
      cases test : p.run s with
      | mk b u =>
        rw [test] at h
        cases b with
        | false => cases h
        | true =>
          have kind := (PromiseTry.probe_iff (p.before s) p.probe).mp (by
            change (p.run s).1 = true
            rw [test])
          exact .cons kind (PromiseTry.abort_stops _ _) test (ih _ h)
  · intro h
    induction h with
    | nil => rfl
    | cons _ _ test _ ih =>
      rw [trials,test]
      exact ih

variable {s t : State} {ps : List Trial}

theorem Observed.untouched (ok : Observed s ps t) :
    t.world.tasks = s.world.tasks ∧ t.world.nextPair = s.world.nextPair ∧
    t.world.trace = s.world.trace ∧ t.saved = s.saved ∧ t.count = s.count := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @cons s t u p _ _ stop step _ ih =>
    obtain ⟨_,tasks,pair,native,saved,count⟩ := p.arguments s
    have effect := congrArg Prod.snd step
    dsimp only at effect
    rw [← effect] at ih
    exact ⟨ih.1.trans (stop.tasks.trans tasks), ih.2.1.trans (stop.pair.trans pair),
      ih.2.2.1.trans (stop.native.trans native), ih.2.2.2.1.trans (stop.saved.trans saved),
      ih.2.2.2.2.trans (stop.count.trans count)⟩

theorem Observed.expected (ok : Observed s ps t) :
    ∀ p ∈ ps, p.probe.receiver.kind = p.probe.expected := by
  induction ok with
  | nil => intro p mem; cases mem
  | cons same _ _ _ ih =>
    intro p mem
    cases mem with
    | head => exact same
    | tail _ later => exact ih p later

def attempt (s : State) (h : Option Header) (ps : List Trial) : Bool × State :=
  let (ok,t) := verify s (prior h)
  if ok then trials t ps else (false,t)

def Attempted (s : State) (h : Option Header) (ps : List Trial) (u : State) : Prop :=
  ∃ t, Recorded s (prior h) t ∧ Observed t ps u

theorem attempt_iff (s u : State) (h : Option Header) (ps : List Trial) :
    attempt s h ps = (true,u) ↔ Attempted s h ps u := by
  unfold attempt
  constructor
  · intro ok
    cases r : verify s (prior h) with
    | mk b t =>
      rw [r] at ok
      cases b with
      | false => cases ok
      | true => exact ⟨t,(PromiseTry.verify_iff _ _ _).mp r,(trials_iff _ _ _).mp ok⟩
  · rintro ⟨t,r,q⟩
    rw [(PromiseTry.verify_iff _ _ _).mpr r]
    exact (trials_iff _ _ _).mpr q

end JsProof.Test262.PromiseStatic
