import ObjectRegExpDisplay

/-! A syntax projection for a non-Unicode Term grammar. The
caller supplies the complete nontrivial terms and their static
checks (captures, references, duplicate names and inner errors).
Ordinary PatternCharacters contribute no such facts. Extending
the first and last Alternative with slash and g preserves every
such check, even across a top-level disjunction. This lemma is
about grammar only. It does not preserve the language accepted
by the matcher after the extension. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDisplay.Syntax
open Values (Text)

structure Grammar where
  term : Text → Prop
  early : List (List Text) → Prop

def ordinary (c : Nat) :=
  decide (c < 65536) && ![94,36,92,46,42,43,63,40,41,91,93,123,125,124].contains c

inductive Alternative (g : Grammar) : Text → List Text → Prop where
  | empty : Alternative g [] []
  | char : ordinary c = true → Alternative g s facts → Alternative g (c :: s) facts
  | term : g.term t → Alternative g s facts → Alternative g (t ++ s) (t :: facts)

inductive Pattern (g : Grammar) : Text → List (List Text) → Prop where
  | last : Alternative g s a → Pattern g s [a]
  | branch : Alternative g l a → Pattern g r rest → Pattern g (l ++ 124 :: r) (a :: rest)

def Valid (g : Grammar) (s : Text) := ∃ facts, Pattern g s facts ∧ g.early facts

def display (s : Text) : Text := 47 :: (s ++ [47,103])

theorem last_char (h : Alternative g s a) (plain : ordinary c = true) :
    Alternative g (s ++ [c]) a := by
  induction h with
  | empty => exact .char plain .empty
  | char hh _ ih => exact .char hh ih
  | term hh _ ih => rw [List.append_assoc];exact .term hh ih

theorem trailing (h : Pattern g s facts) (plain : ordinary c = true) :
    Pattern g (s ++ [c]) facts := by
  induction h with
  | last t => exact .last (last_char t plain)
  | branch l _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .branch l ih

theorem leading (h : Pattern g s facts) (plain : ordinary c = true) :
    Pattern g (c :: s) facts := by
  cases h with
  | last t => exact .last (.char plain t)
  | branch l r => exact .branch (.char plain l) r

theorem wrapped (h : Pattern g s facts) : Pattern g (display s) facts := by
  have slash : ordinary 47 = true := rfl
  have letter : ordinary 103 = true := rfl
  have both := trailing (trailing h slash) letter
  rw [List.append_assoc] at both
  exact leading both slash

theorem safe (h : Valid g s) : Valid g (display s) := by
  obtain ⟨facts,tree,early⟩ := h
  exact ⟨facts,wrapped tree,early⟩

/-- The required part of the EscapeRegExpPattern postcondition.
The projection is deliberately indifferent to matcher result,
escaping choices, and canonicalization of the pattern. -/
structure Printed (g : Grammar) (s : Text) : Prop where
  grammar : Valid g s
  string : Text.Representable (display s)

theorem initialized (h : Printed g s) : Valid g (display s) ∧ Text.Representable (display s) :=
  ⟨safe h.grammar,h.string⟩

end JsProof.Objects.RegExpDisplay.Syntax
