import Test262ArrayBareRead
import ObjectArrayBareGuards

/-!
The two Script modes get the same top-level thisArg for the installer
and the same undefined receiver for every subsequent bare call.
Prelude operands are values. The intrinsic map assumes the unmodified
standard Array prototype and the two indicated well-known symbols.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open Objects.ArrayBare (Site Method)
open Assignments (ascii)


def verify (p : Program) : Bool :=
  p.sites.all fun s => guards.all fun k => decide (k ≠ s.name)

open Objects.ArrayBare (Open Hoisted Sequence Installed)
open Objects.ArrayBare.Guards (State world encode events request ops)

def Trace (mode : Bool) (p : Program) (initial : TopLevel.Env) :=
  ∃ declared watched finalEnv,
    Hoisted mode initial (p.sites.map Site.name) declared ∧
    Installed declared.target 50 guards watched ∧
    (∀ call : Calls State, ArrayCallback.Executes (ops call)
      (world (guards.map encode) declared.target 50) (request mode)
      ⟨.normal .undef,world (guards.map encode) watched (50 + guards.length),events 0 guards⟩) ∧
    Sequence mode guards {declared with target := watched} p.sites finalEnv

def Passed (p : Program) :=
  ∀ mode : Bool, ∀ initial : TopLevel.Env, Open initial →
    (∀ k ∈ guards, initial.target.own k = none) → Trace mode p initial

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify, Values.checked_all] at ok
  have clear : ∀ s ∈ p.sites, s.name ∉ guards := by
    intro s member no
    have each := ok s member
    rw [Values.checked_all] at each
    exact (of_decide_eq_true (each s.name no)) rfl
  intro mode initial opened absent
  obtain ⟨declared,watched,t,init,done,calls⟩ :=
    Objects.ArrayBare.complete mode (keys:=guards) (by decide) clear initial opened absent
  exact ⟨declared,watched,t,init,done,fun call =>
    Objects.ArrayBare.Guards.executes call mode (by decide) done,calls⟩

def fresh : TopLevel.Env := {target := {prototype := some 6}}

theorem Passed.realized {p : Program} (pass : Passed p) (mode : Bool) :
    Trace mode p fresh :=
  pass mode fresh ⟨rfl,rfl,fun _ => .inl rfl⟩ (fun _ _ => rfl)
end JsProof.Test262.ArrayBare
