import Test262LiteralSpaceScan

/-!
A finite lemma lifts all 25 single-character separators to the relational scanner. Its input is generated from the whitespace definition. Actual programs are always re-scanned from their original bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSpace
open Values (Text)
open Objects.RegExpSpaceTable (canonical listed)
open Objects.Assign (bind_some_iff)

/-- Canonical UTF-8 for the BMP scalar subset used by the ECMA table. -/
def utf8 (n : Nat) : Input :=
  if n < 128 then [Char.ofNat n]
  else if n < 2048 then [Char.ofNat (192+n/64),Char.ofNat (128+n%64)]
  else [Char.ofNat (224+n/4096),Char.ofNat (128+(n/64)%64),Char.ofNat (128+n%64)]

def exampleInput (u : Nat) := bytes "/x/g" ++ utf8 u ++ [';']
def exampleTokens (u : Nat) : Tokens := ⟨[],"/x/g",[u],[]⟩

theorem table_size : canonical.length = 25 := by rfl

theorem table_checked :
    canonical.all (fun u => decide (scan (exampleInput u) = some (exampleTokens u))) = true :=
  by decide +kernel

theorem each {p : Nat → Bool} {xs : List Nat} (all : xs.all p = true) {n} (mem : n ∈ xs) :
    p n = true := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (show p x && xs.all p = true from all)
    cases mem with
    | head => exact head
    | tail _ rest => exact ih tail rest

theorem separates {u} (white : NumericText.space u = true) :
    Scanned (exampleInput u) (exampleTokens u) :=
  scan_iff.mp (of_decide_eq_true (each table_checked ((listed u).mp white)))

theorem lines (u) : (exampleTokens u).newline = isLine u :=
  Bool.or_false _

end JsProof.Test262.LiteralSpace
