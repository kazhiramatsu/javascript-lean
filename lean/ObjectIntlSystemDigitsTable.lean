import ObjectIntlCatalog
import Test262Reflexivity

/-!
ECMA-402 (2026) Table 30. A linear alphabet stores its starting
Unicode code point. Han decimal is the sole nonconsecutive row.
These are code points, not UTF-16 code units. The test harness table
is a separate input that must agree with these facts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemDigits
open Values (Text)
open Options (ascii)

inductive Alphabet where
  | linear (first : Nat)
  | han
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  key : Text
  alphabet : Alphabet
  deriving Repr, DecidableEq, Lean.ToExpr

def table : List Entry :=
  [⟨ascii "adlm",.linear 0x1E950⟩, ⟨ascii "ahom",.linear 0x11730⟩, ⟨ascii "arab",.linear 0x660⟩,
   ⟨ascii "arabext",.linear 0x6F0⟩, ⟨ascii "bali",.linear 0x1B50⟩, ⟨ascii "beng",.linear 0x9E6⟩,
   ⟨ascii "bhks",.linear 0x11C50⟩, ⟨ascii "brah",.linear 0x11066⟩, ⟨ascii "cakm",.linear 0x11136⟩,
   ⟨ascii "cham",.linear 0xAA50⟩, ⟨ascii "deva",.linear 0x966⟩, ⟨ascii "diak",.linear 0x11950⟩,
   ⟨ascii "fullwide",.linear 0xFF10⟩, ⟨ascii "gara",.linear 0x10D40⟩, ⟨ascii "gong",.linear 0x11DA0⟩,
   ⟨ascii "gonm",.linear 0x11D50⟩, ⟨ascii "gujr",.linear 0xAE6⟩, ⟨ascii "gukh",.linear 0x16130⟩,
   ⟨ascii "guru",.linear 0xA66⟩, ⟨ascii "hanidec",.han⟩, ⟨ascii "hmng",.linear 0x16B50⟩,
   ⟨ascii "hmnp",.linear 0x1E140⟩, ⟨ascii "java",.linear 0xA9D0⟩, ⟨ascii "kali",.linear 0xA900⟩,
   ⟨ascii "kawi",.linear 0x11F50⟩, ⟨ascii "khmr",.linear 0x17E0⟩, ⟨ascii "knda",.linear 0xCE6⟩,
   ⟨ascii "krai",.linear 0x16D70⟩, ⟨ascii "lana",.linear 0x1A80⟩, ⟨ascii "lanatham",.linear 0x1A90⟩,
   ⟨ascii "laoo",.linear 0xED0⟩, ⟨ascii "latn",.linear 0x30⟩, ⟨ascii "lepc",.linear 0x1C40⟩,
   ⟨ascii "limb",.linear 0x1946⟩, ⟨ascii "mathbold",.linear 0x1D7CE⟩, ⟨ascii "mathdbl",.linear 0x1D7D8⟩,
   ⟨ascii "mathmono",.linear 0x1D7F6⟩, ⟨ascii "mathsanb",.linear 0x1D7EC⟩, ⟨ascii "mathsans",.linear 0x1D7E2⟩,
   ⟨ascii "mlym",.linear 0xD66⟩, ⟨ascii "modi",.linear 0x11650⟩, ⟨ascii "mong",.linear 0x1810⟩,
   ⟨ascii "mroo",.linear 0x16A60⟩, ⟨ascii "mtei",.linear 0xABF0⟩, ⟨ascii "mymr",.linear 0x1040⟩,
   ⟨ascii "mymrepka",.linear 0x116DA⟩, ⟨ascii "mymrpao",.linear 0x116D0⟩, ⟨ascii "mymrshan",.linear 0x1090⟩,
   ⟨ascii "mymrtlng",.linear 0xA9F0⟩, ⟨ascii "nagm",.linear 0x1E4F0⟩, ⟨ascii "newa",.linear 0x11450⟩,
   ⟨ascii "nkoo",.linear 0x7C0⟩, ⟨ascii "olck",.linear 0x1C50⟩, ⟨ascii "onao",.linear 0x1E5F1⟩,
   ⟨ascii "orya",.linear 0xB66⟩, ⟨ascii "osma",.linear 0x104A0⟩, ⟨ascii "outlined",.linear 0x1CCF0⟩,
   ⟨ascii "rohg",.linear 0x10D30⟩, ⟨ascii "saur",.linear 0xA8D0⟩, ⟨ascii "segment",.linear 0x1FBF0⟩,
   ⟨ascii "shrd",.linear 0x111D0⟩, ⟨ascii "sind",.linear 0x112F0⟩, ⟨ascii "sinh",.linear 0xDE6⟩,
   ⟨ascii "sora",.linear 0x110F0⟩, ⟨ascii "sund",.linear 0x1BB0⟩, ⟨ascii "sunu",.linear 0x11BF0⟩,
   ⟨ascii "takr",.linear 0x116C0⟩, ⟨ascii "talu",.linear 0x19D0⟩, ⟨ascii "tamldec",.linear 0xBE6⟩,
   ⟨ascii "telu",.linear 0xC66⟩, ⟨ascii "thai",.linear 0xE50⟩, ⟨ascii "tibt",.linear 0xF20⟩,
   ⟨ascii "tirh",.linear 0x114D0⟩, ⟨ascii "tnsa",.linear 0x16AC0⟩, ⟨ascii "tols",.linear 0x11DE0⟩,
   ⟨ascii "vaii",.linear 0xA620⟩, ⟨ascii "wara",.linear 0x118E0⟩, ⟨ascii "wcho",.linear 0x1E2F0⟩]

def indices := [0,1,2,3,4,5,6,7,8,9]

def ideograph : Nat → Nat
  | 0 => 0x3007 | 1 => 0x4E00 | 2 => 0x4E8C | 3 => 0x4E09 | 4 => 0x56DB
  | 5 => 0x4E94 | 6 => 0x516D | 7 => 0x4E03 | 8 => 0x516B | _ => 0x4E5D

def Alphabet.symbol : Alphabet → Nat → Nat
  | .linear first,i => first+i
  | .han,i => ideograph i

def Alphabet.codepoints (a : Alphabet) := indices.map a.symbol
def Alphabet.values (a : Alphabet) := a.codepoints.map Text.encode
def Alphabet.source (a : Alphabet) := a.values.flatten

def scalar (n : Nat) := decide (n < 0x110000 ∧ (n < 0xD800 ∨ 0xDFFF < n))

def Alphabet.check : Alphabet → Bool
  | .han => (indices.map ideograph).all scalar
  | .linear first => decide (first+9 < 0x110000 ∧ (first+9 < 0xD800 ∨ 0xDFFF < first))

theorem keys : table.map Entry.key = Catalogue.digits := by kernel_rfl
theorem count : table.length = 78 := by kernel_rfl
theorem allChecked : table.all (fun r => r.alphabet.check) = true := by kernel_rfl
theorem checked {r : Entry} (m : r ∈ table) : r.alphabet.check = true :=
  (Values.checked_all _ _).mp allChecked r m

end JsProof.Objects.Intl.SystemDigits
