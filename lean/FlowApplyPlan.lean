import FlowForwardAgreement
import FlowObjectAccept
import FlowSeries
import Test262ApplyEffects

/-! Execute each test's apply command with the shared list algorithm.
A profile-specific request supplies the body, including its strict or
sloppy this binding. An assertion checks the exit in the resulting heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ApplyComposition
open ApplyEffects
open Objects.FunctionDispatch.Effects (Method)
open Flow.ObjectEffect (require require_iff inspect inspect_iff)
open Flow.Observation (exit record)

abbrev Script (A : Type) := Flow.Plan Store Flow.Forward.Profile.Call Flow.Reply A
abbrev Sys := Flow.Forward.Profile.Sys ApplyEffects.State

def expansion (strict : Bool) (b : ApplyEffects.Body) := Flow.Forward.Profile.expand (invoke strict b)
def machine (strict : Bool) (b : ApplyEffects.Body) := Flow.plain (expansion strict b)

def call (m : Method) (self array : V) : Script Flow.Reply :=
  Flow.Forward.applyWith (Flow.Forward.Profile.arrayLike active ops 64) m (.object target) self array

def expect (p : Script (Flow.Exit A)) (out : Objects.Completion A)
    [DecidableEq (Objects.Completion A)] : Script Unit :=
  p.bind fun r => require (decide (record r = some out))

variable {sys : Sys} {h t : Store} {b : ApplyEffects.Body} {strict : Bool}
  {m : Method} {v self array : V} {out : Objects.Completion V}

theorem expect_iff {p : Script (Flow.Exit A)} {answer : Objects.Completion A}
    [DecidableEq (Objects.Completion A)] :
    Flow.Runs sys (expect p answer) h () t ↔ Flow.Runs sys p h (exit id answer) t := by
  rw [expect,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,step,rest⟩
    obtain ⟨ok,rfl⟩ := require_iff.mp rest
    rw [Flow.Observation.record_sound (of_decide_eq_true ok)] at step
    exact step
  · intro ran
    exact ⟨_,_,ran,require_iff.mpr ⟨decide_eq_true (Flow.Observation.record_exit _),rfl⟩⟩

theorem call_iff :
    Flow.Runs (machine strict b) (expect (call m self array) out) h () t ↔
      runList m strict b h self array = some (out,t) :=
  expect_iff.trans Flow.Forward.Profile.applyWith.iff

theorem normal_iff {i : Nat} :
    Flow.Runs (machine strict b) (expect (call m self (.object i)) (.normal v)) h () t ↔
      Returned strict b h self i 64 v t :=
  call_iff.trans returned

def failure (m : Method) (x : V) (e : ApplyEffects.Exception) : Script Unit :=
  .read fun h =>
    let p := call m (.primitive .null) x
    match x,e with
    | .object i,.sentinel =>
      (expect p (.throwValue (fault h))).bind fun _ => inspect fun t => decide (t = thrownState h i)
    | .primitive _,.typeError | .symbol _,.typeError =>
      (expect p .typeError).bind fun _ => inspect fun t => decide (t = h)
    | _,_ => .blocked "wrong exception expectation"

theorem leaves_iff {u : Store} {p : Script Unit} :
    Flow.Runs sys (p.bind fun _ => inspect fun w => decide (w = u)) h () t ↔
      Flow.Runs sys p h () t ∧ t = u := by
  rw [Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,a,b⟩
    obtain ⟨hit,rfl⟩ := inspect_iff.mp b
    exact ⟨a,of_decide_eq_true hit⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(),_,a,inspect_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem failure_iff {e : ApplyEffects.Exception} :
    Flow.Runs (machine strict b) (failure m v e) h () t ↔ Rejected m b strict h v e t := by
  constructor
  · intro ran
    rw [failure,Flow.Runs.read_iff] at ran
    cases v <;> cases e <;> dsimp only at ran <;> try cases ran
    all_goals
      rw [leaves_iff,call_iff] at ran
      obtain ⟨hit,rfl⟩ := ran
      first
      | exact .getter (ApplyEffects.failure_iff.mp hit)
      | exact .invalid (fun _ h => by cases h) hit
  · intro proof
    rw [failure,Flow.Runs.read_iff]
    cases proof with
    | getter failed => exact leaves_iff.mpr ⟨call_iff.mpr (ApplyEffects.failure_iff.mpr failed),rfl⟩
    | invalid no hit =>
      cases v with
      | object i => exact False.elim (no i rfl)
      | _ => exact leaves_iff.mpr ⟨call_iff.mpr hit,rfl⟩

end JsProof.Test262.ApplyComposition
