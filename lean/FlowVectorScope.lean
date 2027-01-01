import FlowLocalRealm
import FlowForwardAgreement
import FlowSeries
import Test262FunctionCallVectors

/-! The receiver and test variables persist across blocks. Each call
has the temporary invocation realm chosen by FunctionCallVectors,
including the strict or sloppy receiver algorithm of that probe. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardComposition
open Objects.FunctionDispatch (Invoke)
open FunctionCallVectors
open DescriptorScripts (Store)
open Objects.FunctionSurface (V)
open Flow.Observation (exit record)
open Flow.LocalRealm (isolated modify)

abbrev Operation := Invoke DescriptorScripts.State
abbrev Script (L A : Type) := Flow.LocalRealm.Code Operation L Store
  Flow.Forward.Profile.Call Flow.Reply A
def expansion {L : Type} : Flow.Expansion (L × Store)
    (Operation × Flow.Forward.Profile.Call) Flow.Reply :=
  Flow.LocalRealm.expand Flow.Forward.Profile.expand

def machine (L : Type) := Flow.plain (expansion (L := L))

def forward (arg : V) (q : Objects.FunctionDispatch.Request) :=
  Flow.Forward.run (Flow.Forward.Profile.basic enabled noList) arg q (.object FunctionThis.target)

def checkExit (out : Flow.Reply) (expected : Objects.Completion V) : Script L Unit :=
  if record out = some expected then .done () else .blocked "unexpected probe result"

def probeWith (op : Operation) (arg : V) (q : Objects.FunctionDispatch.Request)
    (expected : Objects.Completion V) : Script L Unit :=
  (isolated op realm (forward arg q)).bind fun answer => checkExit answer expected

variable {L : Type} {s t : L × Store} {arg : V} {q : Objects.FunctionDispatch.Request}
  {expected : Objects.Completion V} {op : Operation}

theorem checkExit_iff {out : Flow.Reply} :
    Flow.Runs (machine L) (checkExit out expected) s () t ↔
      out = exit id expected ∧ s = t := by
  rw [checkExit]
  split
  · next same =>
      rw [Flow.Runs.done_iff,Flow.Observation.record_sound same,and_iff_right rfl,and_iff_right rfl]
  · next bad =>
      constructor
      · intro h; cases h
      · rintro ⟨rfl,_⟩
        exact False.elim (bad (Flow.Observation.record_exit _))

theorem probe_iff :
    Flow.Runs (machine L) (probeWith op arg q expected) s () t ↔
      (∃ u, Objects.FunctionDispatch.run enabled noList op realm arg q (.object FunctionThis.target) =
        some (expected,u)) ∧ s = t := by
  rw [probeWith,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,first,rest⟩
    obtain ⟨rfl,rfl⟩ := checkExit_iff.mp rest
    obtain ⟨⟨heap,ran⟩,eq⟩ := Flow.LocalRealm.isolated_iff.mp first
    exact ⟨⟨heap,Flow.Forward.Profile.run.iff.mp ran⟩,eq⟩
  · rintro ⟨⟨heap,ran⟩,rfl⟩
    refine ⟨_,s,?_,checkExit_iff.mpr ⟨rfl,rfl⟩⟩
    exact Flow.LocalRealm.isolated_iff.mpr ⟨⟨heap,Flow.Forward.Profile.run.iff.mpr ran⟩,rfl⟩

theorem performs_iff {strict : Bool} {p : Probe} :
    Flow.Runs (machine L) (probeWith (body strict p) arg q (.normal .undef)) s () t ↔
      performs strict p arg q = true ∧ s = t := by
  rw [probe_iff,performs]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨u,hit⟩; rw [hit]; rfl
  · cases Objects.FunctionDispatch.run enabled noList (body strict p) realm arg q
      (.object FunctionThis.target) with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨r,u⟩ := pair
      cases r with
      | normal v =>
        cases v with
        | primitive d =>
          cases d with
          | undef => exact fun _ => ⟨u,rfl⟩
          | _ => intro bad; cases bad
        | _ => intro bad; cases bad
      | _ => intro bad; cases bad

def attempt (strict : Bool) (find : L → Option Probe) (arg : V)
    (q : Objects.FunctionDispatch.Request) : Script L Unit :=
  .read fun w =>
    match find w.1 with
    | none => .blocked "unset probe"
    | some p => probeWith (body strict p) arg q (.normal .undef)

theorem attempt_iff {strict : Bool} {find : L → Option Probe} :
    Flow.Runs (machine L) (attempt strict find arg q) s () t ↔
      ∃ p, find s.1 = some p ∧ performs strict p arg q = true ∧ s = t := by
  rw [attempt,Flow.Runs.read_iff]
  cases find s.1 with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some p =>
    constructor
    · exact fun ran => ⟨p,rfl,performs_iff.mp ran⟩
    · rintro ⟨_,eq,ok⟩; cases eq; exact performs_iff.mpr ok

end JsProof.Test262.ForwardComposition
