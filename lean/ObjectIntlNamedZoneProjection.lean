import ObjectIntlNamedZonePremises
import ValueDomain

/-!
A finite, case-unambiguous projection of Zone and Link records used
to show that the registry premises can be met simultaneously. The
projection does not enumerate the world's zones and is not used to
infer absence outside this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

def record (a b : String) : Zone := ⟨ascii a,ascii b⟩
def table : List Zone := [
  record "UTC" "UTC",record "Europe/Prague" "Europe/Prague",
  record "Europe/Bratislava" "Europe/Bratislava",
  record "Australia/Canberra" "Australia/Sydney",
  record "Atlantic/Jan_Mayen" "Arctic/Longyearbyen",
  record "Pacific/Truk" "Pacific/Chuuk",record "Etc/UCT" "UTC",record "Etc/GMT0" "UTC",
  record "Etc/GMT" "UTC",record "Etc/UTC" "UTC",record "GMT" "UTC",
  record "Asia/Calcutta" "Asia/Kolkata",record "Asia/Kolkata" "Asia/Kolkata"]

def consistent (a b : Zone) :=
  if a.fold = b.fold then decide (a.name = b.name ∧ a.primary = b.primary) else true

theorem consistent_table : (table.all (fun a => table.all (consistent a))) = true :=
  by kernel_rfl

def projection : Zones [] where
  records := table
  unique := by
    intro a ha b hb eq
    have ok := (Values.checked_all _ _).mp ((Values.checked_all _ _).mp consistent_table a ha) b hb
    rw [consistent,ite_eq_left eq,decide_eq_true_eq] at ok
    cases a with
    | mk an ap =>
      cases b with
      | mk bn bp =>
        change an = bn ∧ ap = bp at ok
        rw [ok.1,ok.2]
  published := by intro _ no; cases no

theorem isMissing {s : Text} (absent : locate s table = none) : Excluded table s := by
  intro z mem eq
  have here := present (cat:=projection) mem eq
  change locate s table = some z at here
  rw [absent] at here
  cases here

theorem isPresent {s : Text} (ok : select .identifier s table = some s) : Listed projection s := by
  suffices h : ∀ zs : List Zone, select .identifier s zs = some s →
      ∃ t, (⟨s,t⟩ : Zone) ∈ zs from h table ok
  intro zs
  induction zs with
  | nil => intro no;cases no
  | cons z zs ih =>
    rw [select,locate]
    split
    · intro yes
      have e : z.name = s := Option.some.inj yes
      refine ⟨z.primary,?_⟩
      rw [← e]; exact .head _
    · intro yes
      obtain ⟨t,mem⟩ := ih yes
      exact ⟨t,.tail _ mem⟩

def eligible (f : Form) (s : Text) :=
  check f s &&
  match f with
  | .bad | .legacy => (locate s table).isNone
  | .utc => true
  | .etc | .links => decide (select .identifier s table = some s)

theorem feasible {f s} (ok : eligible f s = true) : Premises projection f s := by
  have hit := (Bool.and_eq_true _ _).mp ok
  refine ⟨fun _ => .head _,?_,?_,?_⟩
  · intro site z mem eq
    have absent : locate s table = none := by
      rcases site with rfl|rfl <;> exact Option.isNone_iff_eq_none.mp hit.2
    exact False.elim (isMissing absent z mem eq)
  · intro site _
    rcases site with rfl|rfl <;> exact isMissing (Option.isNone_iff_eq_none.mp hit.2)
  · intro required _
    cases f with
    | bad | legacy | utc => cases required
    | links | etc => exact isPresent (of_decide_eq_true hit.2)

end JsProof.Objects.Intl.NamedZone
