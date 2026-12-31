import Test262IntlNamedZoneRead
import ObjectIntlNamedZoneLoop

/-!
Retain both the normative loop and the first alternative failure.
An unimplemented path, a different lane, an empty list and a different
failing entry all remain outside this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNamedZone
open Values (Text Number)
open Objects


open Intl.NamedZone
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)

open Intl.NumericAbrupt (Ready base)
open Intl.NamedZone (Loop)

inductive Lane where
  | standard | legacy | proposal
  deriving Repr, Lean.ToExpr, DecidableEq

def lane : Form → Lane
  | .bad | .utc => .standard
  | .legacy => .legacy
  | .links | .etc => .proposal

def details (f : Form) (x : Entry) :=
  if f = .links then x.detail.isSome else x.detail.isNone

def verify (path : Lane) (p : Program) :=
  decide (lane p.form = path) && decide (p.rows.length = p.form.count) &&
  p.rows.all (details p.form) && p.keys.all (eligible p.form) &&
  decide (observe p.form 0 p.keys = expected p.form)

structure Passed (path : Lane) (p : Program) : Prop where
  matched : lane p.form = path
  size : p.keys.length = p.form.count
  diagnostic : ∀ x ∈ p.rows, details p.form x = true
  locale : Collected p.form.locale
  conditional : ∀ {xs} (cat : Zones xs) h, Ready h →
    (∀ s ∈ p.keys, Premises cat p.form s) → Loop cat p.form h p.keys
  exercised : Loop projection p.form base p.keys
  firstFailure : First p.form 0 p.keys (expected p.form)

theorem verified {p : Program} {path : Lane} (yes : verify path p = true) : Passed path p := by
  unfold verify at yes
  obtain ⟨abc,stop⟩ := (Bool.and_eq_true _ _).mp yes
  obtain ⟨ab,ok⟩ := (Bool.and_eq_true _ _).mp abc
  obtain ⟨a,more⟩ := (Bool.and_eq_true _ _).mp ab
  obtain ⟨route,count⟩ := (Bool.and_eq_true _ _).mp a
  refine ⟨of_decide_eq_true route,?_,(Values.checked_all _ _).mp more,collected _,
    fun _ _ ready pre => runs ready pre ok,instantiated ok,?_⟩
  · rw [Program.keys,List.length_map,of_decide_eq_true count]
  · rw [← of_decide_eq_true stop]
    exact first _ _ _

end JsProof.Test262.IntlNamedZone
