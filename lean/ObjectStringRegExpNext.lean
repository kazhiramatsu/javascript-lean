import ObjectStringLiteralPattern
import ObjectArraySearchWindow

/-! A global, non-sticky, non-Unicode RegExp iterator for concatenations
of plain code units, including the empty pattern. The cursor stores the
next integer to be written to lastIndex. Reading it back uses ToLength.
The proof requires headroom for the extra step after an empty match. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.RegExpIteration
open Values (Text Number)
open ArraySearch (limit truncate toLength)

structure Match where
  entries : List Text
  index : Nat
  subject : Text
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Cursor where
  | ready (i : Nat)
  | done
  deriving Repr, Lean.ToExpr, DecidableEq

def Cursor.lastIndex : Cursor → Number
  | .ready i => .ofNat i
  | .done => .posZero

inductive Item where
  | undefined
  | result (record : Match)
  deriving Repr, Lean.ToExpr, DecidableEq

def Item.done : Item → Bool
  | .undefined => true
  | .result _ => false

def observed (s q : Text) (i : Nat) : Match := ⟨[q],i,s⟩

def advance (q : Text) (i : Nat) := if q.isEmpty then i+1 else i+q.length

def next (s q : Text) (c : Cursor) : Item × Cursor :=
  match c with
  | .done => (.undefined,.done)
  | .ready _ =>
    match Occurrence.first s q (toLength (truncate c.lastIndex)) with
    | none => (.undefined,.done)
    | some i => (.result (observed s q i),.ready (advance q i))

theorem exhausted (s q : Text) : next s q .done = (.undefined,.done) ∧
    Cursor.done.lastIndex = .posZero ∧ Item.undefined.done = true := ⟨rfl,rfl,rfl⟩

theorem advance_eq (q : Text) (i : Nat) : advance q i = Replacement.next q i := by
  cases q with
  | nil => rfl
  | cons hd rest =>
    change i + (hd :: rest).length = i + max 1 (hd :: rest).length
    rw [Nat.max_eq_right (show 1 ≤ (hd :: rest).length from Nat.zero_lt_succ _)]

theorem beyond_safe :
    toLength (truncate (Cursor.ready (limit+1)).lastIndex) = limit := by
  rw [Cursor.lastIndex,ArraySearch.trunc_nat (by decide),toLength,
    Nat.min_eq_right (Nat.le_succ _)]

theorem boundary {s : Text} (long : s.length = limit) :
    next s [] (.ready (limit+1)) =
      (.result (observed s [] limit),.ready (limit+1)) := by
  rw [next,beyond_safe,Occurrence.first_empty (Nat.le_of_eq long.symm)]
  rfl

theorem plain {q : Text} (letters : q.all LiteralPattern.plain = true) :
    LiteralPattern.At s q i ↔ Occurrence.At s q i := by
  cases q with
  | nil =>
    rw [Occurrence.empty]
    exact ⟨fun a => a.1,fun le => ⟨le,_,.empty⟩⟩
  | cons x xs =>
    apply LiteralPattern.at_iff
    exact (Bool.and_eq_true ..).mpr ⟨rfl,letters⟩

theorem first_iff {q : Text} (letters : q.all LiteralPattern.plain = true) :
    LiteralPattern.First s q n i ↔ Replacement.First s q n i := by
  constructor
  · rintro ⟨lo,hit,before⟩
    exact ⟨lo,(plain letters).mp hit,fun j a b c => before j a b ((plain letters).mpr c)⟩
  · rintro ⟨lo,hit,before⟩
    exact ⟨lo,(plain letters).mpr hit,fun j a b c => before j a b ((plain letters).mp c)⟩

theorem emit {s q : Text} (small : n ≤ limit)
    (letters : q.all LiteralPattern.plain = true)
    (found : LiteralPattern.First s q n i) :
    next s q (.ready n) = (.result (observed s q i),.ready (Replacement.next q i)) := by
  have search := Replacement.first_iff.mpr ((first_iff letters).mp found)
  rw [next,Cursor.lastIndex,ArraySearch.length_nat small,search,← advance_eq]

theorem finish {s q : Text} (small : n ≤ limit)
    (letters : q.all LiteralPattern.plain = true)
    (absent : ∀ i, n ≤ i → ¬LiteralPattern.At s q i) :
    next s q (.ready n) = (.undefined,.done) := by
  have search := Replacement.first_none.mpr (fun i a b => absent i a ((plain letters).mpr b))
  rw [next,Cursor.lastIndex,ArraySearch.length_nat small,search]

end JsProof.Objects.Strings.RegExpIteration
