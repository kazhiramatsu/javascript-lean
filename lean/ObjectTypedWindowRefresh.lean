import ObjectTypedWindowBounds

/-!
ECMA-262 (2025) §23.2.3.27, steps 13-15. Decide whether a byte or
element transfer is needed after TypedArraySpeciesCreate. A zero original
count suppresses the second source witness, but never suppresses creation
or validation of the destination. A positive count requires a fresh source
witness, even if the recalculated span subsequently becomes empty.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Window
open Outcome (after Follows after_iff)
open Species (Produced)

inductive Transfer where
  | empty (result : Witness)
  | copy (result source : Witness) (first count : Nat)
  deriving Repr, DecidableEq

def reload (read : Observe) (src : Witness) := witness read src.id src.view

def refresh (read : Observe) (src : Witness) (span : Span) (result : Witness) :
    Completion Transfer :=
  if span.count = 0 then .normal (.empty result)
  else
    let latest := reload read src
    match latest.length with
    | none => .typeError
    | some n => .normal (.copy result latest span.first (min span.finish n - span.first))

inductive Refreshed (read : Observe) (src : Witness) (span : Span) (result : Witness) :
    Completion Transfer → Prop where
  | skip : span.count = 0 → Refreshed read src span result (.normal (.empty result))
  | invalid : 0 < span.count → (reload read src).outOfBounds = true →
      Refreshed read src span result .typeError
  | bytes : 0 < span.count → (reload read src).length = some n →
      Refreshed read src span result (.normal
        (.copy result (reload read src) span.first (min span.finish n - span.first)))

variable {read : Observe} {src result : Witness} {span : Span} {resp : Completion Transfer}

theorem missing_length {w : Witness} : w.length = none ↔ w.outOfBounds = true := by
  refine ⟨?_,fun off => (out_of_bounds off).1⟩
  intro h
  obtain ⟨id,v,cap⟩ := w
  cases cap with
  | detached => rfl
  | live n =>
    cases ok : (Witness.mk id v (.live n)).outOfBounds with
    | true => rfl
    | false =>
      rw [live_length (live_iff.mp ok)] at h
      cases h

theorem refreshed_iff : refresh read src span result = resp ↔
    Refreshed read src span result resp := by
  constructor
  · rintro rfl
    rw [refresh]
    split
    next zero => exact .skip zero
    next pos =>
      dsimp only
      cases size : (reload read src).length with
      | none => exact .invalid (Nat.pos_of_ne_zero pos) (missing_length.mp size)
      | some n => exact .bytes (Nat.pos_of_ne_zero pos) size
  · intro h
    rw [refresh]
    cases h with
    | skip zero => rw [ite_eq_left zero]
    | invalid pos off =>
      rw [ite_eq_right (Nat.ne_of_gt pos)]
      dsimp only
      rw [(out_of_bounds off).1]
    | bytes pos len =>
      rw [ite_eq_right (Nat.ne_of_gt pos)]
      dsimp only
      rw [len]

theorem check_failure :
    refresh read src span result = .typeError ↔
      0 < span.count ∧ (reload read src).outOfBounds = true := by
  rw [refreshed_iff]
  refine ⟨?_,fun h => .invalid h.1 h.2⟩
  intro h
  cases h with
  | invalid positive off => exact ⟨positive,off⟩

theorem zero_irrelevant (empty : span.count = 0) (first second : Observe) (src result : Witness) :
    refresh first src span result = refresh second src span result := by
  rw [refresh,refresh,ite_eq_left empty,ite_eq_left empty]

theorem clipped_bounds {n m i : Nat} {current : Witness}
    (ok : Refreshed read src span result (.normal (.copy result current i m)))
    (size : current.length = some n) :
    m ≤ span.count ∧ (∀ j, j < m → i+j < n ∧ i+j < span.finish) := by
  cases ok with
  | bytes _ actual =>
    cases Option.some.inj (actual.symm.trans size)
    refine ⟨Nat.sub_le_sub_right (Nat.min_le_left _ _) _,?_⟩
    intro j lt
    have small := Nat.add_lt_of_lt_sub lt
    rw [Nat.add_comm] at small
    exact ⟨Nat.lt_of_lt_of_le small (Nat.min_le_right _ _),
      Nat.lt_of_lt_of_le small (Nat.min_le_left _ _)⟩

variable {S : Type} {ops : Species.Ops S} {h t : Heap S} {out : Outcome S Transfer}

def invoke (ops : Species.Ops S) (src : Witness) (span : Span) (h : Heap S) :=
  after (Species.run ops src (.size span.count) h) fun dst t =>
    some (refresh (ops.load t) src span dst,t)

def Invoked (ops : Species.Ops S) (src : Witness) (span : Span) (h : Heap S) :=
  Follows (Produced ops src (.size span.count) h) fun dst t (out : Outcome S Transfer) =>
    Refreshed (ops.load t) src span dst out.1 ∧ out.2 = t

theorem invoked_iff : invoke ops src span h = some out ↔ Invoked ops src span h out := by
  refine after_iff (fun _ => Species.run_iff) ?_
  intro dst after
  cases out
  constructor
  · intro ok
    cases ok
    exact ⟨refreshed_iff.mp rfl,rfl⟩
  · rintro ⟨ok,rfl⟩
    rw [refreshed_iff.mpr ok]

theorem reason :
    invoke ops src span h = some (.typeError,t) ↔
      Produced ops src (.size span.count) h (.typeError,t) ∨
      ∃ r, Produced ops src (.size span.count) h (.normal r,t) ∧
        0 < span.count ∧ (reload (ops.load t) src).outOfBounds = true := by
  rw [invoked_iff]
  constructor
  · intro ok
    cases ok with
    | typeError failed => exact .inl failed
    | normal made next =>
      obtain ⟨step,eq⟩ := next
      cases eq
      exact .inr ⟨_,made,check_failure.mp (refreshed_iff.mpr step)⟩
  · rintro (bad | ⟨r,made,pos,off⟩)
    · exact .typeError bad
    · exact .normal made ⟨.invalid pos off,rfl⟩

end JsProof.Objects.TypedArrays.Window
