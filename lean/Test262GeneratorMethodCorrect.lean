import Test262GeneratorMethodMachine

/-!
Exact relation between the stack machine and the independent reduction
rules. Exhaustion of the operational budget cannot certify a trace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

theorem fire_sound {h f ps op out} (ok : fire h f ps op = some out) : Fire h f ps op out := by
  cases op with
  | load =>
    rw [fire] at ok
    obtain ⟨_,read,ok⟩ := Defaults.splitBind ok
    cases ok; exact .load read
  | drop =>
    rw [fire] at ok
    cases stack : f.stack with
    | nil => rw [stack] at ok; cases ok
    | cons v tail =>
      rw [stack] at ok
      cases ok; exact .drop stack
  | pause =>
    rw [fire] at ok
    cases stack : f.stack with
    | nil => rw [stack] at ok; cases ok
    | cons v tail =>
      rw [stack] at ok
      cases ok; exact .pause stack
  | finish =>
    rw [fire] at ok
    cases stack : f.stack with
    | nil => rw [stack] at ok; cases ok
    | cons v tail =>
      rw [stack] at ok
      cases ok; exact .finish stack
  | add =>
    rw [fire] at ok
    cases pair : f.stack with
    | nil => rw [pair] at ok; cases ok
    | cons b rest =>
      cases rest with
      | nil => rw [pair] at ok; cases ok
      | cons a tail =>
        rw [pair] at ok
        obtain ⟨_,sum,ok⟩ := Defaults.splitBind ok
        cases ok; exact .add pair sum
  | choose =>
    rw [fire] at ok
    cases stack : f.stack with
    | nil => rw [stack] at ok; cases ok
    | cons v tail =>
      rw [stack] at ok
      cases ok; exact .choose stack rfl
  | delegate =>
    rw [fire] at ok
    obtain ⟨_,global,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,found,ok⟩ := Defaults.splitBind ok
    cases ok; exact .delegate (allowed global) found (Memory.resolve_path found)
  | write =>
    rw [fire] at ok
    obtain ⟨_,wrote,ok⟩ := Defaults.splitBind ok
    cases ok; exact .write wrote
  | store =>
    rw [fire] at ok
    cases stack : f.stack with
    | nil => rw [stack] at ok; cases ok
    | cons v tail =>
      rw [stack] at ok
      obtain ⟨_,global,ok⟩ := Defaults.splitBind ok
      obtain ⟨_,wrote,ok⟩ := Defaults.splitBind ok
      cases ok; exact .store stack (allowed global) wrote
  | reenter =>
    rw [fire] at ok
    obtain ⟨_,global,ok⟩ := Defaults.splitBind ok
    obtain ⟨state,found,ok⟩ := Defaults.splitBind ok
    cases state <;> cases ok
    exact .reenter (allowed global) found
  | caught => cases ok; exact .caught

theorem Fire.run {h f ps op out} (step : Fire h f ps op out) : fire h f ps op = some out := by
  cases step with
  | load read => rw [fire,read]; rfl
  | pause stack | drop stack | finish stack => rw [fire,stack]; rfl
  | add stack sum =>
    rename_i b a tail v
    rw [fire,stack]
    change (do let value ← plus a b
               pure (Move.more ⟨h,{f with stack := value::tail},ps⟩)) = _
    rw [sum]
    rfl
  | choose stack chosen => rw [fire,stack,chosen]; rfl
  | delegate global found _ => rw [fire,global,found]; rfl
  | write wrote => rw [fire,wrote]; rfl
  | store stack global wrote =>
    rename_i v tail x a
    rw [fire,stack,global]
    change (do let after ← h.assign x v
               pure (Move.more ⟨after,{f with stack := tail},ps⟩)) = _
    rw [wrote]
    rfl
  | reenter global hit => rw [fire,global,hit]; rfl
  | caught => rfl

theorem tick_iff {s out} : tick s = some out ↔ Tick s out := by
  constructor
  · intro ok
    rw [tick] at ok
    split at ok
    · cases ok; exact .falloff (by assumption)
    · exact .run (by assumption) (fire_sound ok)
  · intro step
    cases step with
    | falloff done => rw [tick,done]
    | run code op => rw [tick,code]; exact op.run

theorem drive_sound {n s r} (ok : drive n s = some r) : Journey s r := by
  induction n generalizing s with
  | zero => cases ok
  | succ n ih =>
    rw [drive] at ok
    obtain ⟨out,ran,rest⟩ := Defaults.splitBind ok
    cases out with
    | exit => cases rest; exact .stop (tick_iff.mp ran)
    | more => exact .step (tick_iff.mp ran) (ih rest)

theorem Journey.runs {s r} (ran : Journey s r) :
    ∃ n, ∀ extra, drive (extra+n) s = some r := by
  induction ran with
  | stop step =>
    refine ⟨1,fun extra => ?_⟩
    rw [drive,tick_iff.mpr step]
    rfl
  | step step _ ih =>
    obtain ⟨n,done⟩ := ih
    refine ⟨n+1,fun extra => ?_⟩
    rw [Nat.add_succ,drive,tick_iff.mpr step]
    exact done extra

theorem journey_iff {s r} : Journey s r ↔ ∃ n, drive n s = some r := by
  constructor
  · intro ran
    obtain ⟨n,ok⟩ := ran.runs
    exact ⟨_,ok 0⟩
  · rintro ⟨_,ok⟩; exact drive_sound ok

theorem Journey.unique {s r r'} (a : Journey s r) (b : Journey s r') : r = r' := by
  obtain ⟨n,first⟩ := a.runs
  obtain ⟨m,second⟩ := b.runs
  have eq := first m
  rw [Nat.add_comm,second n] at eq
  exact (Option.some.inj eq).symm
end JsProof.Test262.GeneratorMethod
