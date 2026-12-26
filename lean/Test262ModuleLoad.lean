import Test262ModuleSource

/-!
A closed Test262 host. Work starts with the entry name. Resolving a
relative specifier is just lookup in this same-directory table. Pending
requests are visited depth first and in source order. Unknown targets
and exhausted bounds have no result. Before traversing dependencies a
module is marked as seen, so a cycle is not itself a load error.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules

inductive Loaded where
  | ready (visited : List String)
  | failed (name : String) (site : Site)
  deriving Repr, DecidableEq

def requests (m : Record) : List String := m.requests.map Request.name

def load (db : Table) : Nat → List String → List String → Option Loaded
  | 0, _, _ => none
  | _+1, seen, [] => some (.ready seen)
  | fuel+1, seen, name :: rest =>
    if seen.contains name then load db fuel seen rest
    else match findSource name db with
      | none => none
      | some (.invalid site) => some (.failed name site)
      | some (.valid m) => load db fuel (name :: seen) (requests m ++ rest)

inductive Loads (db : Table) : List String → List String → Loaded → Prop where
  | done : Loads db seen [] (.ready seen)
  | skip : seen.contains name = true → Loads db seen rest out → Loads db seen (name :: rest) out
  | failed : seen.contains name = false → findSource name db = some (.invalid site) →
      Loads db seen (name :: rest) (.failed name site)
  | visit : seen.contains name = false → findSource name db = some (.valid m) →
      Loads db (name :: seen) (requests m ++ rest) out → Loads db seen (name :: rest) out

theorem load_sound {db fuel seen names out} (h : load db fuel seen names = some out) :
    Loads db seen names out := by
  induction fuel generalizing seen names with
  | zero => cases h
  | succ fuel ih =>
    cases names with
    | nil => cases h; exact .done
    | cons name rest =>
      rw [load] at h
      cases prior : seen.contains name with
      | true =>
        rw [ite_eq_left prior] at h
        exact .skip prior (ih h)
      | false =>
        rw [ite_eq_right (by rw [prior]; decide)] at h
        cases hit : findSource name db with
        | none => rw [hit] at h; cases h
        | some s =>
          rw [hit] at h
          cases s with
          | invalid site => cases h; exact .failed prior hit
          | valid m => exact .visit prior hit (ih h)

theorem Loads.stable {db seen names out} (h : Loads db seen names out) :
    ∃ k, ∀ n, k ≤ n → load db n seen names = some out := by
  induction h with
  | done =>
    refine ⟨1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · rfl
  | skip prior _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · rw [load, ite_eq_left prior, hk n (Nat.le_of_succ_le_succ enough)]
  | failed prior hit =>
    refine ⟨1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · rw [load, ite_eq_right (by rw [prior]; decide), hit]
  | visit prior hit _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k+1, ?_⟩
    rintro (_ | n) enough
    · cases enough
    · rw [load, ite_eq_right (by rw [prior]; decide), hit]
      exact hk n (Nat.le_of_succ_le_succ enough)

theorem Loads.unique {db seen names a b} (ha : Loads db seen names a) (hb : Loads db seen names b) :
    a = b := by
  obtain ⟨l, left⟩ := ha.stable
  obtain ⟨r, right⟩ := hb.stable
  exact Option.some.inj ((left _ (Nat.le_max_left l r)).symm.trans (right _ (Nat.le_max_right l r)))

theorem Loads.failed_lookup {db seen names name site} (h : Loads db seen names (.failed name site)) :
    findSource name db = some (.invalid site) := by
  generalize endState : Loaded.failed name site = out at h
  induction h with
  | done => cases endState
  | failed _ hit => cases endState; exact hit
  | skip _ _ ih | visit _ _ _ ih => exact ih endState

theorem Loads.failed_condition {files db names name site} (built : table files = some db)
    (h : Loads db [] names (.failed name site)) :
    (∃ f ∈ files, f.name = name ∧ classify f = some (.invalid site)) ∧ ¬ Permitted site :=
  invalid_dependency built h.failed_lookup

def loadBudget : Table → Nat
  | [] => 2
  | (_, .invalid _) :: rest => loadBudget rest
  | (_, .valid m) :: rest => (requests m).length + loadBudget rest

end JsProof.Test262.Modules
