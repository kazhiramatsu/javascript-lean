import ObjectIntlNamedZoneCounter

/-!
The iteration visits each complete argument in list order. Error
allocations use a common evolving heap, so all range exceptions remain
fresh. No mutation or early return in the body can alter later keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

open NumericAbrupt (Ready Caught Store extend)

def effects : Form → Bool
  | .legacy | .bad => true
  | _ => false

variable {xs : List Text}

inductive Loop (cat : Zones xs) (f : Form) : Store → List Text → Prop
  | done {h} : Ready h → Loop cat f h []
  | thrown {h k ks} : effects f = true → Correct cat f k → Caught h .range →
      Loop cat f (extend h .range) ks → Loop cat f h (k::ks)
  | equal {h k ks} : effects f = false → Correct cat f k → Loop cat f h ks → Loop cat f h (k::ks)

theorem visits {cat : Zones xs} {f ks} {h : Store} (ready : Ready h)
    (evidence : ∀ k ∈ ks, Correct cat f k) : Loop cat f h ks := by
  induction ks generalizing h with
  | nil => exact .done ready
  | cons k ks ih =>
    have one := evidence _ (.head _)
    have tail : ∀ x ∈ ks, Correct cat f x := fun x mem => evidence _ (.tail _ mem)
    cases c : effects f with
    | false => exact .equal c one (ih ready tail)
    | true =>
      have caught : Caught h .range := by
        cases f with
        | utc | links | etc => cases c
        | legacy | bad => exact (one .identifier).catches h ready
      exact .thrown c one caught (ih caught.keep tail)

theorem runs {cat : Zones xs} {f ks} {h : Store} (ready : Ready h)
    (pre : ∀ k ∈ ks, Premises cat f k) (ok : ks.all (eligible f) = true) :
    Loop cat f h ks := by
  apply visits ready
  intro k mem
  exact agreement (pre k mem) ((Bool.and_eq_true _ _).mp
    ((Values.checked_all _ _).mp ok k mem)).1

theorem instantiated {f ks} (ok : ks.all (eligible f) = true) :
    Loop projection f NumericAbrupt.base ks :=
  runs NumericAbrupt.ready (fun x mem => feasible ((Values.checked_all _ _).mp ok x mem)) ok

end JsProof.Objects.Intl.NamedZone
