import Test262DynamicClockRead
import Test262DynamicClockClient
import Test262DynamicArgumentLoad

/-!
The source theorem is conditional. It does not grant Date.now monotonicity
or eventual progress. Link and instantiate the exact dependency, then
characterize the possible outcomes for every admitted sequence of calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicClock
open Modules (File)
open ModuleLive
open Values (Number Text)
open Objects.Assign (bind_some_iff)
open DynamicArgument (guard_ok host)
open DynamicHandledThen (Report Observed)

def prepare (owner : String) : Option Env := do
  guard (decide (Modules.link (db owner) owner = some .ready))
  let s ← instantiate (db owner) [skeleton owner]
  guard (decide (slot (start owner) s = some (.direct true (some undef))))
  guard (decide (slot (elapsed owner) s = some (.direct true (some undef))))
  guard (decide (ModuleLive.lookup (db owner) owner "time" = some (.found (elapsed owner))))
  guard (decide (ModuleLive.lookup (db owner) owner "then" = some .absent))
  pure s

theorem initial {owner s} (ok : prepare owner = some s) : Initial owner s := by
  unfold prepare at ok
  obtain ⟨_,linked,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,initialized,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,second,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,found,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,absent,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨Modules.link_sound (of_decide_eq_true (guard_ok linked)),initialized,
    of_decide_eq_true (guard_ok first), of_decide_eq_true (guard_ok second),
    of_decide_eq_true (guard_ok found), of_decide_eq_true (guard_ok absent)⟩

def connect (caller dep : File) : Option Env := do
  let path ← script false caller.source
  let _ ← dependency dep.source
  guard (decide (Modules.Parse.ascii path = some dep.name))
  guard ((host caller.name dep).valid dep.name)
  prepare dep.name

def check : List File → Bool
  | [caller,dep] => (connect caller dep).isSome
  | _ => false

def Exact (a b : Nat) : Prop :=
  (Number.ofNat a).finiteUnits = some (false,a * 2^1074) ∧
  (Number.ofNat b).finiteUnits = some (false,b * 2^1074) ∧
  (Number.ofNat (b-a)).finiteUnits = some (false,b * 2^1074 - a * 2^1074) ∧
  (b-a)+a = b

theorem Finish.precision {c owner s last t u r} (finish : Finish c owner s last t u r) :
    (∀ i, i ≤ last → Exact (c 1) (c (i+2))) ∧ Exact (c 0) (c (last+3)) :=
  ⟨fun _ le => exact_difference finish.dates.bounds (finish.dates.polls _ le),
   exact_difference finish.dates.bounds finish.dates.final⟩

structure Ready (strict : Bool) (caller dep : File) (path : Text) (s : Env) : Prop where
  source : Parsed strict caller.source dep.source path
  requested : Modules.Parse.ascii path = some dep.name
  distinctFiles : (host caller.name dep).valid dep.name = true
  loaded : Initial dep.name s
  completion : ∀ c last, (∃ t u r, Finish c dep.name s last t u r) ↔
    Timing c last ∧ Poll c 0 last
  outcome : ∀ c last t u r, Finish c dep.name s last t u r →
    ((∀ i, i ≤ last → Exact (c 1) (c (i+2))) ∧ Exact (c 0) (c (last+3))) ∧
    Observed (passed c last) r ∧ (r.notices = [[.scalar .undef]] ↔ inner c last ≤ outer c last)
  condition : ∀ c, Ordered c →
    ((∃ last t u r, Finish c dep.name s last t u r ∧ Observed true r) ↔ Progress c)

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ caller dep path s, files = [caller,dep] ∧ Ready strict caller dep path s

theorem valid {caller dep s} (h : connect caller dep = some s) :
    ∀ strict, Pass strict [caller,dep] := by
  unfold connect at h
  obtain ⟨path,main,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨⟩,moduleOk,h⟩ := bind_some_iff.mp h
  obtain ⟨_,sent,h⟩ := bind_some_iff.mp h
  obtain ⟨_,allowed,h⟩ := bind_some_iff.mp h
  have ready := initial h
  exact fun strict => ⟨caller,dep,path,s,rfl,parsed main moduleOk strict,
    of_decide_eq_true (guard_ok sent),guard_ok allowed, ready,
    fun _ _ => completion_iff ready,
    fun _ _ _ _ _ finish => ⟨finish.precision,finish.observed,finish.done_iff⟩,
    fun _ order => success_iff ready order⟩

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  unfold check at ok
  split at ok
  · rename_i caller dep
    cases h : connect caller dep with
    | none => rw [h] at ok; cases ok
    | some s => exact valid h
  · cases ok

/-- Clock readings 0, 0, 101, 99. Each difference is a safe integer but
    the second assertion fails after the wall clock has moved backwards. -/
def rollback : Clock
  | 0 | 1 => 0
  | 2 => 101
  | _ => 99

theorem rollback_failed {owner s} (start : Initial owner s) :
    ∃ t u r, Finish rollback owner s 0 t u r ∧
      r.notices = [[.testError 0]] ∧ r.state.unhandled = [] := by
  have bounded : Bounded rollback := by
    intro i
    unfold rollback
    split <;> decide
  have dates : Timing rollback 0 :=
    ⟨bounded,fun _ _ => Nat.zero_le _,Nat.zero_le _⟩
  have p : Poll rollback 0 0 := .stop ((threshold_iff _).mpr (by decide))
  obtain ⟨t,u,r,finish⟩ := (completion_iff start).mpr ⟨dates,p⟩
  exact ⟨t,u,r,finish,finish.failed (by decide)⟩

end JsProof.Test262.DynamicClock
