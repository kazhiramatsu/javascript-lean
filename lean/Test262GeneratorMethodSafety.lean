import Test262GeneratorMethod
import Test262GeneratorMethodActivity

/-!
No top-level command leaves a variable pointing to an executing
generator. Therefore the cause theorem applies at every reachable
TypeError assertion, even after a previous abrupt completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

def Slot.idle : Slot → Bool
  | .iterator s => s.available
  | _ => true

theorem Memory.clean_install {h : Memory} (pre : h.Clean) (x : String)
    {v : Slot} (idle : v.idle = true) : (h.install x v).Clean := by
  intro y hit
  by_cases eq : y = x
  · cases eq
    rw [Memory.iterator,Memory.slot_install] at hit
    cases v with
    | iterator s => cases s <;> cases hit; cases idle
    | _ => cases hit
  · rw [Memory.iterator_other _ _ eq] at hit
    exact pre y hit

theorem Memory.clean_save {h : Memory} (pre : h.Clean) {decl x v t}
    (idle : Slot.idle v = true) (ok : h.save decl x v = some t) : t.Clean := by
  cases decl with
  | true => cases ok; exact Memory.clean_install pre x idle
  | false =>
    change h.write x v = some t at ok
    rw [Memory.write] at ok
    obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
    cases ok; exact Memory.clean_install pre x idle

theorem Memory.clean_reserve {h : Memory} (pre : h.Clean) (xs : List String) :
    (h.reserve xs).Clean := by
  induction xs generalizing h with
  | nil => exact pre
  | cons x xs ih =>
    exact ih (Memory.clean_install pre x (v := .data .undef) rfl)

theorem Initialized.safe {h e r} (step : Initialized h e r) (pre : h.Clean) :
    r.memory.Clean ∧ r.value.idle = true := by
  cases step with
  | resume ran => exact ⟨ran.clean pre,rfl⟩
  | _ => exact ⟨pre,rfl⟩

theorem Observed.safe {h e r} (step : Observed h e r) (pre : h.Clean) : r.memory.Clean := by
  cases step with
  | direct ran _ => exact ran.clean pre
  | _ => exact pre

theorem Step.safe {h c r} (step : Step h c r) (pre : h.Clean) : r.memory.Clean := by
  cases step with
  | reserve => exact Memory.clean_reserve pre _
  | set start store =>
    obtain ⟨during,ready⟩ := start.safe pre
    exact Memory.clean_save during ready store
  | same first second _ => exact second.safe (first.safe pre)
  | throws inv _ => exact inv.clean pre
  | _ => exact pre

theorem Step.reentered_self {h n r} (step : Step h (.throws n) r) (pre : h.Clean) :
    ∃ x, n.receiver = .variable x ∧ r.memory.iterator x = some .completed := by
  cases step with
  | throws inv _ => exact inv.reentered_self pre rfl

def Cause (c : Command) (r : Report) : Prop :=
  match c with
  | .throws n => ∃ x, n.receiver = .variable x ∧ r.memory.iterator x = some .completed
  | _ => True

theorem Step.cause {h c r} (step : Step h c r) (pre : h.Clean) : Cause c r := by
  cases c with
  | throws n => exact step.reentered_self pre
  | _ => exact True.intro

inductive SafeRun : Memory → List Command → Report → Prop where
  | nil : Memory.Clean h → SafeRun h [] ⟨h,[]⟩
  | cons : Memory.Clean h → Step h c a → Cause c a → SafeRun a.memory cs b →
      SafeRun h (c::cs) ⟨b.memory,a.events ++ b.events⟩

theorem Ran.safe {h cs r} (ran : Ran h cs r) (clean : h.Clean) :
    SafeRun h cs r ∧ r.memory.Clean := by
  induction ran with
  | nil => exact ⟨.nil clean,clean⟩
  | cons step _ ih =>
    obtain ⟨tail,last⟩ := ih (step.safe clean)
    exact ⟨.cons clean step (step.cause clean) tail,last⟩

theorem Success.safe {strict p} (ok : Success strict p) :
    ∃ r, SafeRun {strict} p.commands r ∧ r.memory.Clean ∧ r.observed = true := by
  obtain ⟨_,r,run,test⟩ := ok
  have pre : Memory.Clean {strict} := by intro x impossible; cases impossible
  obtain ⟨safe,last⟩ := run.safe pre
  exact ⟨r,safe,last,test⟩

theorem Pass.safe {strict effective} (ok : Pass strict effective) :
    ∃ ts p r, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      p.valid = true ∧ p.modeOK strict = true ∧ SafeRun {strict} p.commands r ∧
      r.memory.Clean ∧ r.observed = true := by
  obtain ⟨ts,p,text,decoded,valid,success⟩ := ok
  obtain ⟨r,safe,last,checked⟩ := success.safe
  exact ⟨ts,p,r,text,decoded,valid,success.1,safe,last,checked⟩
end JsProof.Test262.GeneratorMethod
