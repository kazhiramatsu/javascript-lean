import ObjectRegExpTrackState

/-! BackreferenceMatcher for all indices of one group name. Guard
the spec's uniqueness assertion. An invalid state is unsupported, not
a backtracking failure. Empty and missing captures both consume zero. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTracks
open RegExpIndices (Span)
open Values (Text)
open RegExpReferenceNames (indices NamesAt)
open RegExpNames (Names)

def active (x : State) : List Nat → List Span
  | [] => []
  | i :: is =>
    match x.slot i with
    | none => active x is
    | some r => r :: active x is

theorem member : r ∈ active x is ↔ ∃ i ∈ is, x.slot i = some r := by
  induction is with
  | nil =>
    constructor
    · intro h;cases h
    · rintro ⟨_,h,_⟩;cases h
  | cons i is ih =>
    rw [active]
    cases found : x.slot i with
    | none =>
      constructor
      · intro h
        obtain ⟨j,m,eq⟩ := ih.mp h
        exact ⟨j,.tail _ m,eq⟩
      · rintro ⟨j,m,eq⟩
        cases m with
        | head => rw [found] at eq;cases eq
        | tail _ m => exact ih.mpr ⟨_,m,eq⟩
    | some a =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨_,.head _,found⟩
        | tail _ m =>
          obtain ⟨j,yes,eq⟩ := ih.mp m
          exact ⟨j,.tail _ yes,eq⟩
      · rintro ⟨j,m,eq⟩
        cases m with
        | head => rw [found] at eq;cases eq;exact .head _
        | tail _ yes => exact .tail _ (ih.mpr ⟨_,yes,eq⟩)

def candidates (x : State) (ns : Names) (name : Text) := active x (indices name 1 ns)

theorem participation :
    r ∈ candidates x ns name ↔ ∃ i, NamesAt name 1 ns i ∧ x.slot i = some r := by
  rw [candidates,member]
  constructor
  · rintro ⟨i,m,v⟩;exact ⟨i,RegExpReferenceNames.names_iff.mp m,v⟩
  · rintro ⟨i,m,v⟩;exact ⟨i,RegExpReferenceNames.names_iff.mpr m,v⟩

theorem inactive : candidates x ns name = [] ↔ ∀ i, NamesAt name 1 ns i → x.slot i = none := by
  constructor
  · intro empty i found
    cases eq : x.slot i with
    | none => rfl
    | some r =>
      have seen := participation.mpr ⟨i,found,eq⟩
      rw [empty] at seen;cases seen
  · intro clear
    cases h : candidates x ns name with
    | nil => rfl
    | cons r rs =>
      have present : r ∈ candidates x ns name := by rw [h];exact .head _
      obtain ⟨i,m,v⟩ := participation.mp present
      rw [clear i m] at v;cases v

abbrev Reply := Option (Option State)
abbrev Continuation := State → Reply
abbrev Matcher := State → Continuation → Reply

def advance (s : Text) (word : Text) (x : State) (k : Continuation) : Reply :=
  if x.index + word.length ≤ s.length ∧ (s.drop x.index).take word.length = word then
    k {x with index := x.index + word.length}
  else some none

def reference (s : Text) (ns : Names) (key : Text) (x : State) (k : Continuation) : Reply :=
  match candidates x ns key with
  | [] => k x
  | [r] => advance s (portion s r) x k
  | _ => none

theorem absent (no : ∀ i, NamesAt key 1 ns i → x.slot i = none) :
    reference s ns key x k = k x := by rw [reference,inactive.mpr no]

theorem conflicting (many : candidates x ns key = r :: t :: tail) :
    reference s ns key x k = none := by rw [reference,many]

theorem sole (only : candidates x ns key = [r]) :
    reference s ns key x k = advance s (portion s r) x k ∧
    ∃ i, NamesAt key 1 ns i ∧ (x.cursor s).slot i = some (portion s r) := by
  refine ⟨by rw [reference,only],?_⟩
  have yes : r ∈ candidates x ns key := by rw [only];exact .head _
  obtain ⟨i,m,eq⟩ := participation.mp yes
  exact ⟨i,m,by rw [text_slot,eq];rfl⟩

def Forward (s : Text) (m : Matcher) :=
  ∀ x, x.Valid s → ∀ k z, m x k = some (some z) →
    ∃ y, y.Valid s ∧ x.index ≤ y.index ∧ k y = some (some z)

theorem advance_forward : Forward s (advance s word) := by
  intro x ok k z hit
  unfold advance at hit
  split at hit
  next yes => exact ⟨_,ok.advance (Nat.le_add_right _ _) yes.1,Nat.le_add_right _ _,hit⟩
  next => cases hit

theorem reference_forward : Forward s (reference s ns name) := by
  intro x ok k z hit
  unfold reference at hit
  split at hit
  · exact ⟨_,ok,Nat.le_refl _,hit⟩
  · exact advance_forward x ok k z hit
  · cases hit

end JsProof.Objects.RegExpTracks
