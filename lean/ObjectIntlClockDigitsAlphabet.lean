import ObjectIntlSystemDigitsTable
import ObjectIntlNumeral

/-!
Separate ResolveLocale and host numbering-system availability from
ECMA-402 Table 30. Han decimal uses a non-linear digit alphabet.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ClockDigits
open Values (Text)
open Options (ascii)
open SystemDigits (Alphabet Entry)

inductive Kind where
  | latn | arab | deva | han
  deriving Repr, Lean.ToExpr, DecidableEq

def kinds := [Kind.latn,.arab,.deva,.han]

def Kind.key : Kind → Text
  | .latn => ascii "latn"
  | .arab => ascii "arab"
  | .deva => ascii "deva"
  | .han => ascii "hanidec"

def Kind.alphabet : Kind → Alphabet
  | .latn => .linear 48
  | .arab => .linear 0x660
  | .deva => .linear 0x966
  | .han => .han

def base := ascii "en-US"

def Kind.extension (k : Kind) := if k = .latn then none else some k.key
def Kind.locale (k : Kind) := if k = .latn then base else Numeral.tag base k.key

def Kind.known (k : Kind) :=
  SystemDigits.table.any fun entry => decide (entry.key = k.key ∧ entry.alphabet = k.alphabet)

theorem known (k : Kind) : k.known = true := by cases k <;> kernel_rfl

theorem listed (k : Kind) : (⟨k.key,k.alphabet⟩ : Entry) ∈ SystemDigits.table := by
  have member (xs : List Entry) :
      (xs.any fun r => decide (r.key = k.key ∧ r.alphabet = k.alphabet)) = true →
      (⟨k.key,k.alphabet⟩ : Entry) ∈ xs := by
    induction xs with
    | nil => intro no; cases no
    | cons x xs ih =>
      intro yes
      obtain ⟨a,b⟩ := x
      by_cases same : a = k.key ∧ b = k.alphabet
      · obtain ⟨rfl,rfl⟩ := same
        exact .head _
      · rw [List.any_cons] at yes
        have miss : decide ((Entry.mk a b).key = k.key ∧ (Entry.mk a b).alphabet = k.alphabet) =
            false := decide_eq_false same
        rw [miss] at yes
        exact .tail _ (ih yes)
  exact member _ (known k)

theorem wellFormed (k : Kind) : k.alphabet.check = true := SystemDigits.checked (listed k)

structure Available (d : Numeral.Catalog) : Prop where
  standard : d.defaultSystem = Kind.latn.key
  advertised : ∀ k : Kind, d.supports k.key = true

theorem resolved {d} (service : Available d) (k : Kind) :
    Numeral.resolve d ⟨base,k.extension,none⟩ = ⟨k.locale,k.key⟩ := by
  cases k with
  | latn =>
    change Numeral.ResultSlots.mk base d.defaultSystem = _
    rw [service.standard]
    rfl
  | arab => exact Numeral.requested (service.advertised .arab) _
  | deva => exact Numeral.requested (service.advertised .deva) _
  | han => exact Numeral.requested (service.advertised .han) _

def glyph (k : Kind) (d : Nat) := Text.encode (k.alphabet.symbol d)
def decimal (k : Kind) : Text := if k = .arab then [0x66B] else [46]
def padded (k : Kind) (v : Nat) := glyph k (v/10%10) ++ glyph k (v%10)
def normal (k : Kind) (v : Nat) := if v < 10 then glyph k v else padded k v

end JsProof.Objects.Intl.ClockDigits
