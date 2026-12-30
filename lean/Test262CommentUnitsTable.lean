import Test262CommentUnitsDigits

/-!
Use four ordinary indexed reads on the original dense array. The resulting spelling is compared as text before it is related to the lexical notion of a line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentUnits
open JsProof.Values (Text Number)
open JsProof.Objects
open GeneratorMeta (ascii key num str)
open NumericSpaces (Steps)
open UriCodec (hex hex_iff)
open LiteralSpace (isLine line_iff)
open Objects.Assign (bind_some_iff)

def alphabet := ascii "0123456789ABCDEF"

def element (c : Nat) := Objects.Value.primitive (.text [c])
def cells := alphabet.map element
def heap : Heap Unit := ⟨[{},ArrayCallback.Dense.buffer (some 0) cells],()⟩

def correct (i : Nat) :=
  decide (Objects.Arrays.slot (cells.map some) i = some (element (hex i)))

theorem table : NumericSpaces.checks correct 0 16 = true := by decide +kernel

theorem lookup (lt : i < 16) : StringUnits.DenseRead heap 1 i (element (hex i)) :=
  StringUnits.dense (xs := cells) rfl (by decide) lt
    (of_decide_eq_true ((NumericSpaces.checks_iff _ _ _).mp table i (Nat.zero_le _) lt))

def Slots (q : Digits) :=
  StringUnits.DenseRead heap 1 q.a (element (hex q.a)) ∧
  StringUnits.DenseRead heap 1 q.b (element (hex q.b)) ∧
  StringUnits.DenseRead heap 1 q.c (element (hex q.c)) ∧
  StringUnits.DenseRead heap 1 q.d (element (hex q.d)) ∧
  (([hex q.a] ++ [hex q.b]) ++ [hex q.c]) ++ [hex q.d] = q.spell

variable {q : Digits}

theorem slots (valid : q.Valid) : Slots q :=
  ⟨lookup valid.1,lookup valid.2.1,lookup valid.2.2.1,lookup valid.2.2.2,rfl⟩

theorem label_eq (valid : q.Valid) (bound : u < 65536) :
    q.spell = (digits u).spell ↔ q.rank = u := by
  constructor
  · intro eq
    have read := parsed valid
    rw [eq,parsed (digits_valid bound),complete] at read
    exact (congrArg NumericText.Digits.value read).symm
  · intro eq
    rw [← eq,Digits.inverse valid]

def classified (s : Text) :=
  decide (s = ascii "000A") || decide (s = ascii "000D") ||
  decide (s = ascii "2028") || decide (s = ascii "2029")

theorem lines (valid : q.Valid) : classified q.spell = isLine q.rank := by
  apply Bool.eq_iff_iff.mpr
  change (decide (q.spell = (digits 10).spell) || decide (q.spell = (digits 13).spell) ||
    decide (q.spell = (digits 8232).spell) || decide (q.spell = (digits 8233).spell)) = true ↔ _
  simp only [Bool.or_eq_true,decide_eq_true_eq,line_iff,
    label_eq valid (by decide : 10 < 65536),label_eq valid (by decide : 13 < 65536),
    label_eq valid (by decide : 8232 < 65536),label_eq valid (by decide : 8233 < 65536)]
  constructor
  · rintro (((h | h) | h) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rintro (h | h | h | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

end JsProof.Test262.CommentUnits
