import ObjectIntegrityLevel

/-! The test of an ordinary object may look at each own descriptor
without invoking getters. The closed-object premise follows the first
check of TestIntegrityLevel. The logical statement includes all own keys. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Integrity

def good (level : Level) (o : Object) (k : Key) : Bool :=
  match o.own k with
  | none => true
  | some d => passes level d

def allKeys (level : Level) (o : Object) : List Key → Bool
  | [] => true
  | k :: keys => good level o k && allKeys level o keys

def test (level : Level) (o : Object) : Bool :=
  !o.extensible && allKeys level o o.ownKeys

def Holds (level : Level) (o : Object) : Prop :=
  o.extensible = false ∧ ∀ k d, o.own k = some d → Satisfies level d

variable {level : Level} {o : Object} {keys : List Key}

theorem allKeys_iff :
    allKeys level o keys = true ↔ ∀ k ∈ keys, ∀ d, o.own k = some d → Satisfies level d := by
  induction keys with
  | nil =>
    constructor
    · intro _ _ mem; cases mem
    · intro _; rfl
  | cons k keys ih =>
    rw [allKeys,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩ j member d hit
      cases member with
      | head => rw [good,hit] at head; exact (passes_iff ..).mp head
      | tail _ rest => exact tail _ rest _ hit
    · intro every
      refine ⟨?_,fun j member => every j (.tail _ member)⟩
      unfold good
      cases hit : o.own k with
      | none => rfl
      | some d => exact (passes_iff ..).mpr (every k (.head _) d hit)

theorem test_iff : test level o = true ↔ Holds level o := by
  rw [test,Bool.and_eq_true,Bool.not_eq_true',allKeys_iff]
  constructor
  · rintro ⟨closed,every⟩
    refine ⟨closed,fun k d hit => every _ ((o.mem_ownKeys k).mpr ?_) d hit⟩
    rw [hit]; rfl
  · rintro ⟨closed,every⟩
    exact ⟨closed,fun k _ => every k⟩

theorem protect_holds (level : Level) (o : Object) : Holds level (protect level o) := by
  refine ⟨rfl,?_⟩
  intro k d hit
  rw [own] at hit
  cases prior : o.own k with
  | none => rw [prior] at hit; cases hit
  | some x =>
    rw [prior] at hit
    cases hit
    exact restrict_ok level x

theorem test_after (level : Level) (o : Object) : test level (protect level o) = true :=
  test_iff.mpr (protect_holds level o)

theorem frozen_sealed (ok : Holds .frozen o) : Holds .sealed o := by
  refine ⟨ok.1,?_⟩
  intro k d hit
  have satisfied := ok.2 k d hit
  cases d <;> exact ⟨satisfied.1,trivial⟩

theorem test_extensible (level : Level) (ok : o.extensible = true) : test level o = false := by
  rw [test,ok]; rfl

theorem writable_not_frozen {k : Key} {v : Value} {e c : Bool}
    (hit : o.own k = some (.data v true e c)) : test .frozen o = false := by
  cases eq : test .frozen o with
  | false => rfl
  | true =>
    have no : true = false := ((test_iff.mp eq).2 _ _ hit).2
    cases no

end JsProof.Objects.Integrity
