import Test262ComputedNumericKeys

/-!
Non-vacuous source coverage for all permitted choices of a shortest numeric name at each definition and use. No tie-breaking implementation policy is an assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedNumeric
open Values (Number Text)
open Values.Binary64 (units infinity distance)
open Decimal (Nearest point point_lt error scale)

open Objects (Object)

inductive MayInstall : Object → List Entry → Object → Prop
  | done : MayInstall o [] o
  | step {e : Entry} : e.name.Allowed k →
      MayInstall (o.put (.string k) (data e.value)) tail after →
      MayInstall o (e::tail) after

theorem Installed.all {o es final} (ok : Installed o es final) (other : Object) :
    MayInstall o es other ↔ other = final := by
  induction ok with
  | done =>
    constructor
    · intro empty; cases empty; rfl
    · rintro rfl; exact .done
  | step _ unique _ ih =>
    constructor
    · intro alternative
      cases alternative with
      | step allowed rest =>
        rw [(unique _).mp allowed] at rest
        exact ih.mp rest
    · intro same
      exact .step ((unique _).mpr rfl) (ih.mpr same)

def check (p : Program) : Bool :=
  match install {} p.entries with
  | none => false
  | some o => p.probes.all (observe o)

def Effects (p : Program) :=
  ∃ o, Installed {} p.entries o ∧ ∀ a ∈ p.probes, Observed o a

theorem every_check {o : Object} {ps : List Probe} :
    ps.all (observe o) = true ↔ ∀ a ∈ ps, Observed o a := by
  induction ps with
  | nil =>
    constructor
    · intro _ _ m; cases m
    · intro _; rfl
  | cons x tail ih =>
    rw [List.all_cons,Bool.and_eq_true,observe_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ a m
      cases m with
      | head => exact first
      | tail _ member => exact rest a member
    · intro ok
      exact ⟨ok _ (.head _),fun _ m => ok _ (.tail _ m)⟩

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases run : install {} p.entries with
    | none => rw [check,run] at ok; cases ok
    | some o =>
      rw [check,run] at ok
      exact ⟨o,install_iff.mp run,every_check.mp ok⟩
  · rintro ⟨o,run,observed⟩
    rw [check,install_iff.mpr run]
    exact every_check.mpr observed

theorem Effects.independent {p : Program} (ok : Effects p) :
    (∃ o, MayInstall {} p.entries o) ∧
    ∀ o, MayInstall {} p.entries o → ∀ a ∈ p.probes,
      (∃ t, a.name.Allowed t) ∧
      ∀ t, a.name.Allowed t → o.own (.string t) = some (data a.expected) := by
  obtain ⟨obj,made,all⟩ := ok
  refine ⟨⟨obj,(made.all obj).mpr rfl⟩,?_⟩
  intro o alt a m
  have seen := all a m
  rw [(made.all o).mp alt]
  obtain ⟨k,_,unique,_⟩ := all a m
  exact ⟨⟨k,(unique k).mpr rfl⟩,fun _ allowed => seen.independent allowed⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

end JsProof.Test262.ComputedNumeric
