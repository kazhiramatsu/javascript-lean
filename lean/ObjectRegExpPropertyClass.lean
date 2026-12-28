import ObjectRegExpPropertyName
import ObjectRegExpNamedSearch

/-! Each term either matches a literal unit or uses a code point
accepted by the property relation. In u mode, complement applies
to the raw table. This evaluator has no ignoreCase flag. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpProperty
open RegExpCore (Cursor character)

inductive Term where
  | point (c : Nat)
  | property (k : Key) (negative : Bool)
  deriving Lean.ToExpr

def Key.atom (k : Key) (neg : Bool) : JsProof.RegExp.Property.Atom := ⟨k.entry.table,neg⟩

def Term.permit (c : Nat) : Term → Bool
  | .point d => decide (c = d)
  | .property k b => decide (c < 0x110000 ∧ k.entry.table.contains c = !b)

def Term.Member (c : Nat) : Term → Prop
  | .point d => c = d
  | .property k b => (k.atom b).accepts c

theorem term_iff : Term.permit c t = true ↔ Term.Member c t := by
  cases t <;> exact decide_eq_true_iff

def any (c : Nat) : List Term → Bool
  | [] => false
  | a :: as => a.permit c || any c as

theorem any_iff : any c ts = true ↔ ∃ t ∈ ts, Term.Member c t := by
  induction ts with
  | nil =>
    constructor
    · intro eq;cases eq
    · rintro ⟨a,h,_⟩;cases h
  | cons x xs ih =>
    rw [any,Bool.or_eq_true,term_iff,ih]
    constructor
    · rintro (eq|⟨a,h,eq⟩)
      · exact ⟨x,.head _,eq⟩
      · exact ⟨a,.tail _ h,eq⟩
    · rintro ⟨a,h,eq⟩
      cases h with
      | head => exact .inl eq
      | tail _ h => exact .inr ⟨a,h,eq⟩

theorem exhaustive (k : Key) (small : c < 0x110000) :
    any c [.property k false,.property k true] = true := by
  rw [any_iff]
  cases seen : k.entry.table.contains c with
  | true => exact ⟨_,.head _,small,seen⟩
  | false => exact ⟨_,.tail _ (.head _),small,seen⟩

structure Rule where
  body : List Term
  inverse : Bool
  unicode : Bool
  deriving Lean.ToExpr

def Rule.permit (p : Rule) (c : Nat) :=
  if p.inverse then !any c p.body else any c p.body

def Rule.Member (p : Rule) (c : Nat) :=
  if p.inverse then ¬∃ t ∈ p.body, Term.Member c t else ∃ t ∈ p.body, Term.Member c t

theorem member_iff {p : Rule} : p.permit c = true ↔ Rule.Member p c := by
  rw [Rule.permit,Rule.Member]
  split
  · rw [Bool.not_eq_true',← Bool.not_eq_true,any_iff]
  · exact any_iff

theorem attempt {p : Rule} {x : Cursor} :
    character p.permit x some = some y ↔
      ∃ c tail, x.rest = c :: tail ∧ p.Member c ∧ y = x.advance tail := by
  constructor
  · intro ok
    rw [character] at ok
    split at ok
    next => cases ok
    next eq =>
      split at ok
      next yes => exact ⟨_,_,eq,member_iff.mp yes,(Option.some.inj ok).symm⟩
      next => cases ok
  · rintro ⟨c,tail,eq,yes,rfl⟩
    simp only [character,eq,member_iff.mpr yes,↓reduceIte]

end JsProof.Objects.RegExpProperty
