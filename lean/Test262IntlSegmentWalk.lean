import Test262IntlSegmentWalkRead
import Test262IntlSegmentWalkLoops
import Test262IntlSegmentWalkRealm

/-!
These scripts need one grapheme per code unit. The theorem retains that data choice explicitly. No assertion about arbitrary encodings, default locales or general word breaking is made.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentWalk
open Values Objects


open Intl.SegmentWalk

def small (s : Text) : Bool := Strings.allowed s && decide (0 < s.length) &&
  decide (s.length ≤ 64) && s.all (fun c => decide (c < 128))

def verify : Program → Bool
  | .shared s out => small s && decide (pairs s s = out)
  | .separate s t out => small s && small t && decide (pairs s t ++ pairs t s = out)
  | .mixed s out => small s && decide (copies (render (items s)) s.length = out)

def Spans (s : Text) (ps : List Piece) := ps = singles s

def Passed : Program → Prop
  | .shared s out =>
      Text.Representable s ∧ IntlSegments.Created s ∧ ∀ ps, Spans s ps →
      Correct .grapheme s ps ∧ Nest s s ps (start ps) out
  | .separate s t out =>
      Text.Representable s ∧ Text.Representable t ∧ IntlSegments.Created s ∧ Again s t ∧
      ∀ ps qs, Spans s ps → Spans t qs →
      Correct .grapheme s ps ∧ Correct .grapheme t qs ∧
      ∃ a b, Nest s t qs (start ps) a ∧ Nest t s ps (start qs) b ∧ a ++ b = out
  | .mixed s out =>
      Text.Representable s ∧ IntlSegments.Created s ∧ Visits s ∧
      ∀ ps, Spans s ps → Correct .grapheme s ps ∧ Checked s 0 s.length out

theorem valid {s} (ok : small s = true) : Text.Representable s :=
  Strings.allowed_iff.mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1).1

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | shared s out =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨valid ok.1,IntlSegments.createdHere s,?_⟩
    intro ps eq
    cases eq
    rw [← ok.2]
    exact ⟨correct _ _ _ (flattened s).symm,nested _ _⟩
  | separate s t out =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨valid ok.1.1,valid ok.1.2,IntlSegments.createdHere _,again s t,?_⟩
    intro ps qs a b
    cases a; cases b
    exact ⟨correct _ _ _ (flattened s).symm, correct _ _ _ (flattened t).symm,
      _,_,nested _ _,nested _ _,ok.2⟩
  | mixed s out =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨valid ok.1,IntlSegments.createdHere _,visits (valid ok.1),?_⟩
    intro ps eq
    cases eq
    rw [← ok.2]
    exact ⟨correct _ _ _ (flattened s).symm,checked s 0 s.length (Nat.zero_add _)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSegmentWalk
