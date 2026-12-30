import Test262IntlDateKindRealm

/-!
Preserve the TimeClip proof for the ordinary Date. ISO constructors use the shared validated Temporal payloads. A named ZonedDateTime only projects its epoch bound and initialized family here. Availability of its original identifier is a separate host premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


set_option exponentiation.threshold 4096
open Temporal (Family Payload World validInstant)
open TemporalConstruct (Input)
open Intl.DateKind (marks index preserves)
open Intl.Options (ascii)

def america := ascii "America/Kentucky/Louisville"
def named : Input → Bool
  | ⟨.zonedDateTime,[.big n,.text zone]⟩ => decide (zone = america) && validInstant n
  | _ => false

def present (x : Input) := x.evaluate.isSome || named x

def Needs (zoneAvailable : Text → Prop) (x : Input) : Prop :=
  named x = true → zoneAvailable america

def SlotCopy (v : Payload) := ∀ (w : World Unit) proto,
  ∃ i next, w.create proto v = some (i,next) ∧ w.Created proto v i next ∧
    ∀ f, next.slots i f = marks (index v.family) f

inductive Created (zoneAvailable : Text → Prop) : Input → Prop where
  | ordinary {x v} : Input.Valid x v → SlotCopy v → Created zoneAvailable x
  | namedZone {n} : zoneAvailable america → validInstant n = true →
      (∀ f, marks (index .zonedDateTime) f = decide (Family.zonedDateTime = f)) →
      Created zoneAvailable ⟨.zonedDateTime,[.big n,.text america]⟩

theorem named_iff {x} (h : named x = true) :
    ∃ n, x = ⟨.zonedDateTime,[.big n,.text america]⟩ ∧ validInstant n = true := by
  rcases x with ⟨family,args⟩
  cases family <;> try cases h
  cases args with
  | nil => cases h
  | cons a xs =>
    cases a <;> try cases h
    cases xs with
    | nil => cases h
    | cons b ys =>
      cases b <;> try cases h
      cases ys <;> try cases h
      rw [named,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨_,by rw [h.1],h.2⟩

theorem made {x : Input} {za} (keep : x.family ≠ .duration) (ok : present x = true)
    (host : Needs za x) : Created za x := by
  rw [present,Bool.or_eq_true] at ok
  rcases ok with plain | zone
  · cases eq : x.evaluate with
    | none => rw [eq] at plain;cases plain
    | some v =>
      have proof := TemporalConstruct.valid eq
      have yes : v.family ≠ .duration := proof.2.2.1.symm ▸ keep
      refine .ordinary proof ?_
      intro w proto
      obtain ⟨i,t,init,ready⟩ := World.created w proto proof.2.2.2
      exact ⟨i,t,init,ready,preserves ready yes⟩
  · obtain ⟨n,rfl,good⟩ := named_iff zone
    exact .namedZone (host zone) good (Intl.DateKind.same_mark (by decide))

def validClock (c : Scenario) :=
  match c with
  | .count => true
  | .grid n => decide (-Dates.limit ≤ (n : Int) ∧ (n : Int) ≤ Dates.limit)

def Legacy : Scenario → Prop
  | .count => True
  | .grid n =>
    Dates.TimeClip.Clips (.ofNat n) (.finite n) ∧
    (Number.ofNat n).finiteUnits = some (false,n*2^1074)

theorem legacy {c} (ok : validClock c = true) : Legacy c := by
  cases c with
  | count => exact True.intro
  | grid n =>
    have fits : (Dates.Epoch.finite ↑n).Valid := by
      unfold Dates.Epoch.Valid
      exact of_decide_eq_true ok
    have le : n ≤ 2^53 :=
      Nat.le_trans (Int.ofNat_le.mp (show (n : Int) ≤ ↑Dates.TimeClip.edge from fits.2)) (by decide)
    exact ⟨(Dates.TimeClip.exact fits) ▸ Dates.TimeClip.clips (.ofNat n),Number.natural_exact le⟩

theorem usable (c : Scenario) {f : Family} (hit : f ∈ c.order) : f ≠ .duration := by
  intro wrong
  cases wrong
  have no : Family.duration ∉ c.order := by cases c <;> rw [Scenario.order] <;> decide
  exact no hit

def accepts (p : Program) :=
  validClock p.choice && decide (p.items.map Input.family = p.choice.order) && p.items.all present

def Available (p : Program) (za : Text → Prop) := ∀ x ∈ p.items, Needs za x

structure Prepared (p : Program) : Prop where
  formatter : Constructed p.parts p.choice
  legacy : Legacy p.choice
  order : p.items.map Input.family = p.choice.order
  ready : ∀ za, Available p za → ∀ x ∈ p.items, Created za x

theorem found {xs : List Input} {x} (h : x ∈ xs) : x.family ∈ xs.map Input.family := by
  induction xs with
  | nil => cases h
  | cons _ _ ih =>
    rw [List.map_cons]
    cases h with
    | head => exact .head _
    | tail _ rest => exact .tail _ (ih rest)

theorem prepared {p} (ok : accepts p = true) : Prepared p := by
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨constructed ..,legacy ok.1.1,ok.1.2,?_⟩
  intro za host x hit
  have visit : x.family ∈ p.choice.order := by
    rw [← ok.1.2]
    exact found hit
  exact made (usable _ visit) ((Values.checked_all ..).mp ok.2 x hit) (host x hit)

end JsProof.Test262.IntlDateKind
