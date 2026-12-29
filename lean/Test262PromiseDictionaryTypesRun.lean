import Test262PromiseDictionaryTypesQueue

/-!
Check both the observed rejection identities and the exact order of source arguments. A bounded run has to finish rather than stop at the first successful check. A pending job, missing callback, wrong constructor or unhandled rejection cannot certify the Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryTypes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def expected (p : Program) (i : Invocation) := cause p.op p.edit i.arg = some i.fault

def done (p : Program) (s : State) : Bool :=
  decide (s.raised.map Invocation.arg = p.args) &&
  s.raised.all (fun i => decide (cause p.op p.edit i.arg = some i.fault)) &&
  decide (s.checked = s.raised.map Invocation.id) &&
  decide (s.reports = [success]) &&
  s.jobs.unhandled.isEmpty

def budget (p : Program) := 7*p.args.length

def verify (p : Program) : Bool :=
  (launch p).any fun s => ((engine p).run s (budget p)).any (done p)

structure Complete (p : Program) (s : State) : Prop where
  order : s.raised.map Invocation.arg = p.args
  why : ∀ i ∈ s.raised, expected p i
  identities : s.checked = s.raised.map Invocation.id
  once : s.reports = [success]
  handled : s.jobs.unhandled = []

def Passed (p : Program) : Prop :=
  ∃ first jobs stop, launch p = some first ∧
    Reactions.Runs (engine p) first jobs stop ∧ jobs.length ≤ budget p ∧ Complete p stop

theorem checked {p : Program} {s : State} (ok : done p s = true) : Complete p s := by
  rw [done,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
  refine ⟨of_decide_eq_true a,?_,of_decide_eq_true c,of_decide_eq_true d,?_⟩
  · intro i found
    unfold expected
    exact of_decide_eq_true ((Values.checked_all _ _).mp b i found)
  · cases h : s.jobs.unhandled with
    | nil => rfl
    | cons a xs => rw [h] at e; cases e

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases call : launch p with
  | none => rw [call] at ok; cases ok
  | some s =>
    rw [call,Option.any_some] at ok
    cases run : (engine p).run s (budget p) with
    | none => rw [run] at ok; cases ok
    | some t =>
      rw [run,Option.any_some] at ok
      obtain ⟨jobs,steps,len⟩ := Reactions.Engine.sound run
      exact ⟨s,jobs,t,call,steps,len,checked ok⟩
end JsProof.Test262.PromiseDictionaryTypes
