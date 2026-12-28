import Test262ThrowCallInvoke

/-!
Every trial has an optional reset, a call whose result becomes the thrown value, and one comparison. A mismatched comparison in a handler throws a failure which is not caught by that same handler. The trace threads global state through any number of trials.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowCall
open TryLoop (Store)
open GeneratorMeta (unpack repack)

inductive Probe where
  | caught (n : Int) | outer (n : Int)
  deriving Lean.ToExpr

structure Trial where
  reset : Option Int
  arg : Option Int
  ret : Answer
  expect : Probe
  deriving Lean.ToExpr

def Trial.begin (p : Trial) (s : Store) := enter p.reset s

def Probe.catches : Probe → TryFlow.Handler Store V
  | .caught n => fun v => if v = .integer n then TryFlow.empty else TryFlow.raise .failure
  | .outer _ => fun _ => TryFlow.empty

def Probe.confirm (s : Store) : Probe → Bool
  | .caught _ => true
  | .outer n => decide (s.get .i = some (.integer n))

def Probe.Matches (v : V) (t : Store) : Probe → Prop
  | .caught n => v = .integer n
  | .outer n => t.get .i = some (.integer n)

def trial (p : Trial) (s : Store) : Option Store := do
  let (.normal _,t) ← TryFlow.run .undef (invoke p.arg p.ret) (some p.expect.catches) none
    (p.begin s) | none
  guard (p.expect.confirm t)
  pure t

def Passed (p : Trial) (s t : Store) : Prop :=
  ∃ v, Invoked p.arg p.ret (p.begin s) v t ∧ p.expect.Matches v t

theorem invoked_throw {arg ret s r t} (ok : invoke arg ret s = some (r,t)) :
    ∃ v, r = .thrown v ∧ Invoked arg ret s v t := by
  obtain ⟨⟨status,inner⟩,ran,ok⟩ := unpack ok
  cases status with
  | error => cases ok
  | ok => cases ok;exact ⟨_,rfl,inner,TryFlow.call_iff.mp ran,rfl⟩

theorem handled_iff {p : Probe} {v t slot w} :
    (∃ z, p.catches v t = some z ∧ TryFlow.restore .undef z = (.normal slot,w)) ∧
      p.confirm w = true ↔ slot = some .undef ∧ w = t ∧ p.Matches v t := by
  cases p with
  | outer n =>
    rw [Probe.Matches,Probe.confirm]
    constructor
    · rintro ⟨⟨_,hit,restored⟩,yes⟩
      cases hit;cases restored;exact ⟨rfl,rfl,of_decide_eq_true yes⟩
    · rintro ⟨rfl,rfl,hit⟩
      exact ⟨⟨_,rfl,rfl⟩,decide_eq_true hit⟩
  | caught n =>
    dsimp only [Probe.catches]
    by_cases same : v = .integer n
    · rw [ite_eq_left same]
      constructor
      · rintro ⟨⟨_,hit,restored⟩,_⟩
        cases hit;cases restored;exact ⟨rfl,rfl,same⟩
      · rintro ⟨rfl,rfl,_⟩
        exact ⟨⟨_,rfl,rfl⟩,rfl⟩
    · rw [ite_eq_right same]
      constructor
      · rintro ⟨⟨_,hit,restored⟩,_⟩
        cases hit;cases restored
      · rintro ⟨_,_,bad⟩;exact False.elim (same bad)

theorem trial_iff {p s t} : trial p s = some t ↔ Passed p s t := by
  constructor
  · intro ran
    obtain ⟨⟨status,w⟩,ok,ran⟩ := unpack ran
    cases status with
    | normal slot =>
      obtain ⟨_,yes,eq⟩ := unpack ran
      cases eq
      have h := TryFlow.run_iff.mp ok
      obtain ⟨⟨r,u⟩,_,hit,_⟩ := TryFlow.run_iff.mp ok
      obtain ⟨v,rfl,call⟩ := invoked_throw hit
      obtain ⟨_,rfl,test⟩ := handled_iff.mp
        ⟨(TryFlow.caught_iff hit).mp h,GeneratorMeta.guarded yes⟩
      exact ⟨_,call,test⟩
    | _ => cases ran
  · rintro ⟨v,call,test⟩
    have ran := invoked_iff.mpr call
    obtain ⟨caught,yes⟩ := (handled_iff (p := p.expect)).mpr ⟨rfl,rfl,test⟩
    have h : TryFlow.Execution .undef (invoke p.arg p.ret) (some p.expect.catches) none
        (p.begin s) (.normal (some .undef),t) := (TryFlow.caught_iff ran).mpr caught
    refine repack (TryFlow.run_iff.mpr h) ?_
    change (guard (p.expect.confirm t = true) >>= _) = _
    rw [yes]
    rfl

abbrev Program := List Trial

def run : Program → Store → Option Store
  | [],s => some s
  | p::ps,s => do run ps (← trial p s)

inductive Trace : Program → Store → Store → Prop where
  | done : Trace [] s s
  | next : Passed p s t → Trace ps t u → Trace (p::ps) s u

theorem run_iff {ps s t} : run ps s = some t ↔ Trace ps s t := by
  induction ps generalizing s with
  | nil =>
    constructor
    · intro hit;cases hit;exact .done
    · intro hit;cases hit;rfl
  | cons p ps ih =>
    constructor
    · intro hit
      rw [run] at hit
      obtain ⟨_,ok,tail⟩ := unpack hit
      exact .next (trial_iff.mp ok) (ih.mp tail)
    · intro flow
      cases flow with
      | next step tail =>
        rw [run]
        exact repack (trial_iff.mpr step) (ih.mpr tail)

def Observed (p : Program) : Prop := ∃ t, Trace p {} t
def check (p : Program) := (run p {}).isSome

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro good
    cases hit : run p {} with
    | none => rw [check,hit] at good;cases good
    | some v => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,ran⟩;rw [check,run_iff.mpr ran];rfl

end JsProof.Test262.ThrowCall
