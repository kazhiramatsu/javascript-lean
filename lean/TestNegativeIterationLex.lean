import TestNegativeIterationGrammar
import TextValue

/-!
A left-anchored extension of the binding window. Optional member access
has its own token. The marks + and & represent ++ and += respectively. Complete strings may occur in throw statements in setter
bodies, with quoted content hidden from the pattern parser.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.IterationErrors

open Bindings (Tokens TokenKind)

private theorem follow {xs ys zs} (a : Suffix xs ys) (b : Suffix ys zs) : Suffix xs zs := by
  induction a with
  | same => exact b
  | skip _ ih => exact .skip (ih b)

private def thenTail (a : Tail xs) (b : Tail a.rest) : Tail xs :=
  ⟨b.rest, follow a.suffix b.suffix⟩

private theorem quotedTail {q cs content tail}
    (h : JsProof.Values.Text.quoted q cs = some (content, tail)) :
    Suffix cs tail := by
  obtain ⟨pre, cut, size⟩ := JsProof.Values.Text.quoted_source h
  rw [cut]
  clear cut h size
  induction pre with
  | nil => exact .skip .same
  | cons c cs ih => exact .skip ih

private def extra : (cs : List Char) → Option (TokenKind × Tail cs)
  | 'l' :: 'e' :: 't' :: rest =>
    match Header.trim rest with
    | '[' :: _ => some (.word ⟨"let", false⟩, skip 'l' (skip 'e' (skip 't' (here rest))))
    | _ => none
  | '+' :: '+' :: rest => some (.mark '+', skip '+' (skip '+' (here rest)))
  | '+' :: '=' :: rest => some (.mark '&', skip '+' (skip '=' (here rest)))
  | '?' :: '.' :: rest =>
    match rest with
    | c :: cs =>
      if '0' ≤ c && c ≤ '9' then none
      else some (.mark '?', skip '?' (skip '.' (here (c :: cs))))
    | [] => none
  | '.' :: rest => some (.mark '.', skip '.' (here rest))
  | q :: cs =>
    match seen : JsProof.Values.Text.quoted q cs with
    | some (_, rest) => some (.mark '"', skip q ⟨rest, quotedTail seen⟩)
    | none => none
  | [] => none

/-- No evidence depends on whether the final suffix is empty. Every
    violation needs a positive delimiter such as a semicolon or an actual
    in/of operator. -/
def window : Nat → (cs : List Char) → Tokens × Tail cs
  | 0, cs => Bindings.window 96 cs
  | n + 1, cs =>
    let (first, next) := Bindings.window 96 cs
    match extra next.rest with
    | none => (first, next)
    | some (token, step) =>
      let (last, tail) := window n step.rest
      (first ++ token :: last, thenTail next (thenTail step tail))

end JsProof.Test262.Negative.IterationErrors
