import ObjectIntlPhrasePatterns

/-!
ECMA-402 §§18.1.1, 18.5.2–5. The signed branch follows
PartitionNumberPattern with the mathematical value and signDisplay
auto. The magnitude branch represents the extra absolute-value step
required by the observed negative-input expectations. Never apply
that step to tense selection, zero treatment or auto lookups.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Phrase
open Values (Text)
open Options (ascii)
abbrev Pieces := List (Text × Text)

def integer (digits : Text) := (ascii "integer",digits)

def decimal (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

def wholeParts (pl : Bool) (n : Nat) : Pieces :=
  let digits := decimal n
  if (if pl then 5 else 4) ≤ digits.length then
    let i := digits.length-3
    [integer (digits.take i),(ascii "group",if pl then [160] else [44]),integer (digits.drop i)]
  else [integer digits]

def fractionParts (pl : Bool) (q : Sample) : Pieces :=
  if q.cents = 0 then []
  else [(ascii "decimal",if pl then [44] else [46]),(ascii "fraction",decimal q.cents)]

def numeric (pol : Policy) (l : Layout) (q : Sample) : Pieces :=
  let digits := wholeParts l.pl q.whole ++ fractionParts l.pl q
  if pol = .signed ∧ q.negative ∧ q.numerator ≠ 0 then
    (ascii "minusSign",[45])::digits
  else digits

def parts (policy : Policy) (l : Layout) (u : UnitId) (q : Sample) : List Relative.Part :=
  match exception l u q with
  | some label => [⟨ascii "literal",label,none⟩]
  | none => Relative.makeParts u.word (pattern l u q) (numeric policy l q)

def formatted (policy : Policy) (l : Layout) (u : UnitId) (q : Sample) : Text :=
  (parts policy l u q).flatMap Relative.Part.value

/-- The identity and heap shape of the returned parts array are
inherited from the shared RelativeTimeFormat model. -/
theorem allocated (policy : Policy) (l : Layout) (u : UnitId) (q : Sample)
    (h : Relative.Memory) :
    let ps := parts policy l u q
    Relative.Built (Relative.build h ps) h.nodes.length
      (Relative.refs (h.nodes.length+1) ps) ps :=
  Relative.built ..

theorem coincide (l : Layout) (u : UnitId) (q : Sample)
    (h : q.negative = false ∨ q.numerator = 0) :
    parts .signed l u q = parts .magnitude l u q := by
  have same : numeric .signed l q = numeric .magnitude l q := by
    simp only [numeric]
    rw [ite_eq_right (fun hh => h.elim (fun a => Bool.noConfusion (a.symm.trans hh.2.1))
      (fun a => hh.2.2 a)),ite_eq_right (fun hh => Policy.noConfusion hh.1)]
  rw [parts,parts,same]

theorem zero (u : UnitId) (p : Policy) :
    parts p .automatic u .zero = parts p .automatic u .minusZero := by
  cases u <;> rfl

end JsProof.Objects.Intl.Phrase
