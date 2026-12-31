import ObjectIntlNamedZoneOptions
import ObjectIntlNamedZoneASCII

/-!
Registry facts are data inputs rather than hidden axioms. A named
lookup may have any primary spelling. The corresponding link target
in a diagnostic string is never used as the expected output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

def keys := ["Europe/Prague","Europe/Bratislava","Australia/Canberra",
  "Atlantic/Jan_Mayen","Pacific/Truk","Etc/UCT","Etc/GMT0","Etc/GMT","Etc/UTC","GMT"].map ascii

def nonNames := ["MEZ","cnsha","invalid","ACT","AET","AGT","ART","AST","BET","BST",
  "CAT","CNT","CST","CTT","EAT","ECT","IET","IST","JST","MIT","NET","NST","PLT",
  "PNT","PRT","PST","SST","VST"].map ascii

def UTC := ascii "UTC"

inductive Form where
  | bad | legacy | utc | links | etc
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.proposal : Form → Bool
  | .links | .etc => true
  | _ => false

def Form.locale : Form → Locale
  | .bad | .utc => .german
  | .legacy => .implicit
  | .links | .etc => .empty

def Form.count : Form → Nat
  | .bad => 8
  | .legacy => 25
  | .utc => 2
  | .links => 7
  | .etc => 3

def unsupported (s : Text) :=
  candidate s && (!zoneName s || Canonical.admitted s nonNames)

def check : Form → Text → Bool
  | .bad | .legacy => unsupported
  | .utc => fun s => valid s && simple s && decide (fold s = fold UTC) && decide (uppercase s = UTC)
  | .links | .etc => fun s => valid s && Canonical.admitted s keys

variable {xs : List Text}

def Listed (cat : Zones xs) (s : Text) := ∃ y, (⟨s,y⟩ : Zone) ∈ cat.records

structure Premises (cat : Zones xs) (f : Form) (s : Text) : Prop where
  utc : f = .utc → (⟨UTC,UTC⟩ : Zone) ∈ cat.records
  spelling : f = .bad ∨ f = .legacy →
    ∀ z ∈ cat.records, fold s = z.fold → zoneName s = true
  absent : f = .bad ∨ f = .legacy → s ∈ nonNames → Excluded cat.records s
  present : f.proposal = true → s ∈ keys → Listed cat s

def Correct (cat : Zones xs) (f : Form) (s : Text) : Prop :=
  match f with
  | .bad | .legacy => ∀ e, Rejected e cat.records s
  | .utc => Strings.Casing.Transformed .upper s UTC ∧
    ∀ e, Returned e cat.records s UTC
  | .etc | .links => Returned .identifier cat.records s s

theorem rejectWith {cat : Zones xs} {f s}
    (site : f = .bad ∨ f = .legacy) (pre : Premises cat f s) (ok : unsupported s = true) :
    ∀ e, Rejected e cat.records s := by
  rw [unsupported,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  apply rejected ok.1
  rcases ok.2 with bad|member
  · exact fun z mem eq => Bool.false_ne_true (bad.symm.trans (pre.spelling site _ mem eq))
  · exact pre.absent site (Canonical.admits member)

theorem acceptWith {cat : Zones xs} {s}
    (pre : Premises cat .utc s) (ok : check .utc s = true) : Correct cat .utc s := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq] at ok
  refine ⟨?_,?_⟩
  · rw [← ok.2]
    exact converted ok.1.1.2 .upper
  · intro e
    have hit := returned (pre.utc rfl) ok.1.2 ok.1.1.1 e
    cases e <;> exact hit

theorem linkWith {cat : Zones xs} {f s}
    (site : f.proposal = true) (pre : Premises cat f s)
    (ok : (valid s && Canonical.admitted s keys) = true) :
    Returned .identifier cat.records s s := by
  rw [Bool.and_eq_true] at ok
  obtain ⟨y,hit⟩ := pre.present site (Canonical.admits ok.2)
  exact returned hit rfl ok.1 .identifier

theorem agreement {cat : Zones xs} {f s} (pre : Premises cat f s) (ok : check f s = true) :
    Correct cat f s := by
  cases f with
  | bad => exact rejectWith (.inl rfl) pre ok
  | legacy => exact rejectWith (.inr rfl) pre ok
  | utc => exact acceptWith pre ok
  | links | etc => exact linkWith rfl pre ok

end JsProof.Objects.Intl.NamedZone
