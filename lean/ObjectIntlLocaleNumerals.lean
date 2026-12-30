import ObjectIntlLocaleDirection
import ObjectEnumerateArray

/-!
NumberingSystemsOfLocale for matched locales with no Unicode extension.
ECMA-402 (2026) §15.5.12 returns one element. The distinct tc39/ecma402#1074
draft (head 4ac300dc8733f201d74d09bc23787b10f9082606) filters a preferred
list of identifiers. Both rules use the same locale data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleNumerals
open Values (Text)
open Options (ascii)

structure Catalog where
  first : Text
  more : List Text
  used : List Text

def Catalog.supported (d : Catalog) := d.first :: d.more
def Catalog.current (d : Catalog) := [d.first]
def has (x : Text) (xs : List Text) := xs.any (fun y => decide (x = y))

def Catalog.draft (d : Catalog) := d.used.filter fun x => has x d.supported

structure Admissible (d : Catalog) : Prop where
  unique : d.used.Nodup
  top : d.draft.head? = some d.first
  fits : d.draft.length ≤ Arrays.maxLength

theorem current_agrees (d : Catalog) (r : Info.Data) (t : Info.Tag)
    (link : r.numbering t = some d.first) : r.numeral t = d.current := by
  rw [Info.Data.numeral,link]; rfl

theorem same_head {d : Catalog} (ok : Admissible d) :
    d.draft.head? = d.current.head? := ok.top

theorem has_iff {x : Text} {xs : List Text} : has x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | cons a xs ih =>
    change (decide (x = a) || has x xs) = true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

theorem draft_member {d : Catalog} {x : Text} :
    x ∈ d.draft ↔ x ∈ d.used ∧ x ∈ d.supported := by
  rw [Catalog.draft,List.mem_filter,has_iff]

/-- For dense strings and an omitted fromIndex, return the first strictly
equal index if present. A missing index represents the Number result -1. -/
def index (x : Text) : List Text → Option Nat
  | [] => none
  | y::ys => if x = y then some 0 else (index x ys).map Nat.succ

theorem index_iff (x : Text) (xs : List Text) :
    (index x xs).isSome = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | cons y ys ih =>
    rw [index,List.mem_cons]
    cases decEq x y with
    | isTrue eq =>
      rw [ite_eq_left eq]; exact ⟨fun _ => .inl eq,fun _ => rfl⟩
    | isFalse eq =>
      rw [ite_eq_right eq,or_iff_right eq,← ih]
      cases index x ys <;> exact Iff.rfl

def slot : List Text → Nat → Option Text
  | [], _ => none
  | a::_,0 => some a
  | _::ys,n+1 => slot ys n

theorem index_in_bounds {x : Text} {xs : List Text} {i : Nat}
    (hit : index x xs = some i) : i < xs.length ∧ slot xs i = some x := by
  induction xs generalizing i with
  | nil => cases hit
  | cons y ys ih =>
    rw [index] at hit
    cases decEq x y with
    | isTrue eq =>
      rw [ite_eq_left eq] at hit
      have same : 0 = i := Option.some.inj hit
      rw [← same,eq]
      exact ⟨Nat.zero_lt_succ _,rfl⟩
    | isFalse eq =>
      rw [ite_eq_right eq] at hit
      cases find : index x ys with
      | none => rw [find] at hit; cases hit
      | some n =>
        rw [find] at hit
        have same : n+1 = i := Option.some.inj hit
        rw [← same]
        exact ⟨Nat.succ_lt_succ (ih find).1, (ih find).2⟩

theorem difference {x : Text} {d : Catalog}
    (used : x ∈ d.used) (available : x ∈ d.supported) (other : x ≠ d.first) :
    (index x d.draft).isSome = true ∧ index x d.current = none := by
  refine ⟨(index_iff x _).mpr (draft_member.mpr ⟨used,available⟩),?_⟩
  rw [Catalog.current,index,ite_eq_right other]; rfl

def values (xs : List Text) := xs.map (fun x => Value.primitive (.text x))

theorem dense {S : Type} {xs : List Text} (small : xs.length ≤ Arrays.maxLength)
    (f : Arrays.Factory S) (h : Heap S) :
    ∃ i t, Enumerate.create f h (values xs) = some (i,t) ∧
      Enumerate.Created f h (values xs) i t := by
  have size : (values xs).length ≤ Arrays.maxLength := by
    rw [values,List.length_map]; exact small
  obtain ⟨i,t,built⟩ := Enumerate.create_small f h size
  exact ⟨i,t,built,Enumerate.created built⟩

theorem slot_value (xs : List Text) (n : Nat) :
    Enumerate.element (values xs) n = (slot xs n).map (fun x => .primitive (.text x)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem found_text {S : Type} {xs : List Text} {f : Arrays.Factory S} {h t : Heap S} {i}
    (made : Enumerate.Created f h (values xs) i t)
    (small : xs.length ≤ Arrays.maxLength) {x n} (hit : index x xs = some n) :
    ∃ o, t.node i = some o ∧ o.own (Assign.indexKey n) =
      some (Descriptor.fresh (.primitive (.text x))) := by
  obtain ⟨bound,eq⟩ := index_in_bounds hit
  obtain ⟨o,got,own⟩ := made.index n (Nat.lt_of_lt_of_le bound small)
  rw [slot_value,eq] at own
  exact ⟨o,got,own⟩

end JsProof.Objects.Intl.LocaleNumerals
