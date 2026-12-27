import Test262TypedArrayWriteState

/-! Check the post-conversion index against the post-conversion
capacity. Only an actual hit may write bytes. The selected codec and
byte order agree with reads on that same view. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects TypedArrays DataViews
open TypedArrayIndex (Snapshot Valid converted)
open Values (Number Datum)

def position (w : Witness) (n : Number) : Option Nat :=
  match TypedArrayIndex.locate w n with
  | .hit i => some i
  | _ => none

theorem position_iff : position w n = some i ↔ Valid w n i := by
  rw [position,← TypedArrayIndex.valid_iff]
  cases TypedArrayIndex.locate w n <;> constructor <;> intro h <;> cases h <;> rfl

theorem invalid_iff : position w n = none ↔ ∀ i, ¬Valid w n i := by
  constructor
  · intro absent i present
    rw [position_iff.mpr present] at absent;cases absent
  · intro missing
    cases found : position w n with
    | none => rfl
    | some i => exact False.elim (missing i (position_iff.mp found))

variable {S : Type}

def encode (c : Layout) (d : Datum) :=
  (TypedArrayResize.format c.view.element).encode (converted c.view.element d)

def write (c : Layout) (s : State S) (i word : Nat) :=
  {s with bytes := ((c.snapshot s).span i).write word s.bytes}

def commit (c : Layout) (s : State S) (n : Number) (d : Datum) : Option (State S) :=
  match position (c.record s) n with
  | none => some s
  | some i => do
    let (word,_) ← encode c d
    return write c s i word

inductive Mutation (c : Layout) (s : State S) (n : Number) (d : Datum) : State S → Prop where
  | invalid : (∀ i, ¬Valid (c.record s) n i) → Mutation c s n d s
  | hit : Valid (c.record s) n i → encode c d = some (word,nan) →
      Mutation c s n d (write c s i word)

variable {c : Layout} {s t : State S} {n : Number} {d : Datum}

theorem commit_iff : commit c s n d = some t ↔ Mutation c s n d t := by
  constructor
  · intro ok
    rw [commit] at ok
    cases found : position (c.record s) n with
    | none => rw [found] at ok;cases ok;exact .invalid (invalid_iff.mp found)
    | some i =>
      rw [found] at ok
      obtain ⟨⟨_,_⟩,encoded,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .hit (position_iff.mp found) encoded
  · intro ok
    cases ok with
    | invalid absent => rw [commit,invalid_iff.mpr absent]
    | hit valid encoded =>
      rw [commit,position_iff.mpr valid]
      change (encode _ _).bind _ = _
      rw [encoded];rfl

theorem Mutation.frame (effect : Mutation c s n d t) :
    t.capacity = s.capacity ∧ t.heap = s.heap ∧
      ∀ id j, id ≠ c.view.buffer → t.bytes id j = s.bytes id j := by
  cases effect with
  | invalid => exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  | @hit i word _ _ _ =>
    exact ⟨rfl,rfl,fun id j different =>
      (((c.snapshot s).span i).stores word s.bytes).outside id j (.inl different)⟩

theorem Mutation.stored (effect : Mutation c s n d t) (valid : Valid (c.record s) n i) :
    ∃ word nan, encode c d = some (word,nan) ∧ Stores ((c.snapshot s).span i) word s.bytes t.bytes := by
  cases effect with
  | invalid absent => exact False.elim (absent _ valid)
  | @hit j word nan hit encoded =>
    have eq := Option.some.inj ((position_iff.mpr valid).symm.trans (position_iff.mpr hit))
    cases eq
    exact ⟨word,nan,encoded,((c.snapshot s).span i).stores word s.bytes⟩

end JsProof.Test262.TypedArrayWrite
