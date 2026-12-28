import RegExpProperty
import RegExpPropertyData7
import RegExpPropertyData9

/-! Exact property names and aliases from Unicode 17. An accepted
spelling and its matching table are tied to a single UCD Entry.
The names used here consist entirely of ASCII source characters. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpProperty
open Values (Text)
open JsProof.RegExp.Property (Entry)
open JsProof.RegExp.Property.UCD (item66 item424)

inductive Key where
  | hex | unknown
  deriving Lean.ToExpr

def Key.entry : Key → Entry
  | .hex => item66
  | .unknown => item424

def spelling (s : String) := (bytes s).map Char.toNat

def listed (s : Text) : List String → Bool
  | [] => false
  | x :: xs => decide (s = spelling x) || listed s xs

theorem listed_iff : listed s xs = true ↔ ∃ a ∈ xs, s = spelling a := by
  induction xs with
  | nil =>
    constructor
    · intro eq;cases eq
    · rintro ⟨a,h,_⟩;cases h
  | cons x xs ih =>
    rw [listed,Bool.or_eq_true,decide_eq_true_iff,ih]
    constructor
    · rintro (eq|⟨a,h,eq⟩)
      · exact ⟨x,.head _,eq⟩
      · exact ⟨a,.tail _ h,eq⟩
    · rintro ⟨a,h,eq⟩
      cases h with
      | head => exact .inl eq
      | tail _ h => exact .inr ⟨a,h,eq⟩

def resolve (s : Text) :=
  if listed s item66.names then some Key.hex else
  if listed s item424.names then some Key.unknown else none

theorem resolved (ok : resolve s = some k) :
    ∃ a ∈ k.entry.names, s = spelling a := by
  unfold resolve at ok
  split at ok
  next h => cases ok;exact listed_iff.mp h
  split at ok
  next h => cases ok;exact listed_iff.mp h
  next => cases ok

theorem catalogue (k : Key) : k.entry.names =
    match k with
    | .hex => ["Hex_Digit","Hex"]
    | .unknown => ["Script_Extensions=Unknown","Script_Extensions=Zzzz",
        "scx=Unknown","scx=Zzzz"] := by cases k <;> rfl

theorem aliases (k : Key) (h : n ∈ k.entry.names) :
    resolve (spelling n) = some k ∧ (spelling n).all (fun c => decide (c < 128)) = true := by
  rw [catalogue] at h
  cases k <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl <;> exact ⟨rfl,rfl⟩
  · rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

end JsProof.Objects.RegExpProperty
