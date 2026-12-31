import ObjectIntlNamedZonePremises

/-!
One zone, two names. ECMA-402 §6.5.1 permits different primary
spellings over time as the rename waiting period runs. We compare
both projections to the identifier-preserving Temporal revision.
The display is independently parametrized by a shared clock and name
source. These two time-zone strings never compare equal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ClockAlias
open Values (Text)
open Options (ascii field)
open Catalogue (Zone Zones)
open NamedZone (Edition select)

def india (former : Bool) := ascii (if former then "Asia/Calcutta" else "Asia/Kolkata")

def slot (old side : Bool) : Zone := ⟨india side,india old⟩
def table (old) := [slot old true,slot old false]

def inventory (old : Bool) : Zones [] where
  records := table old
  published := by intro x mem;cases mem
  unique := by
    intro a ha b hb eq
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb =>
        cases hb with
        | tail _ no => cases no
        | head => cases eq
    | tail _ ha =>
      cases ha with
      | tail _ no => cases no
      | head =>
        cases hb with
        | head => cases eq
        | tail _ hb =>
          cases hb with
          | head => rfl
          | tail _ no => cases no

theorem hit (old side) : slot old side ∈ (inventory old).records := by
  cases side with
  | false => exact .tail _ (.head _)
  | true => exact .head _

def requested (e old side) := NamedZone.read e (slot old side)

theorem selected (e old side) :
    select e (india side) (table old) = some (requested e old side) :=
  NamedZone.found (hit old side) rfl e

def resolved (e old side) := requested e old side

def agrees (e old side) := decide (resolved e old side = india side)

theorem preserved (old side) : agrees .identifier old side = true := by
  exact decide_eq_true rfl

theorem primary (old side) : agrees .primary old side = decide (side = old) := by
  cases old <;> cases side <;> kernel_rfl

theorem exclusive (old) : agrees .primary old true ≠ agrees .primary old false := by
  cases old <;> decide +kernel

theorem accessible (old side) : Temporal.ISO.zoneOffset (india side) = none ∧
    DateMirror.Zone (NamedZone.registry (table old)) (india side) := by
  refine ⟨?_,.named ⟨?_,?_⟩⟩
  · cases side <;> kernel_rfl
  · cases side <;> kernel_rfl
  · have found := NamedZone.present (s:=india side) (hit old side) rfl
    change (NamedZone.locate (india side) (inventory old).records).isSome = true
    rw [found];rfl

end JsProof.Objects.Intl.ClockAlias
