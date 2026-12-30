import ObjectRegExpQuotationExec
import ObjectRegExpEscape
import Test262RegExpUnicodeLiteral

/-! ECMA-262 (2025) §22.2.6.13.1. An implementation can render a
literal sequence either with its original valid spelling or with
one fixed-width Unicode escape per UTF-16 unit. The two strategies
can compile to exactly the same non-Unicode machine. Their source
getters can nevertheless disagree on a comparison with raw text. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRenderingChoice
open Values (Text)
open RegExpEscape (word readWord word_exact)
open RegExpCore (Code)
open RegExpDisplay (Original Render)
open RegExpQuotation (Admitted Implementation Same wrap)

def plain (c : Nat) :=
  (32 ≤ c && c ≤ 126 && !RegExpEscape.syntaxOrSolidus c) || c == 0x180e

/-- Annex B.1.2 on a capture-free, non-Unicode pattern. At the
end of the pattern no following digit can extend the octal escape.
The admitted lowercase letters exclude CharacterClassEscape,
ControlEscape, hexadecimal or Unicode escape prefixes and assertions. -/
def terminal (c : Nat) : Option Nat :=
  if 49 ≤ c ∧ c ≤ 55 then some (c - 48)
  else if [97,101,103,104,105,106,108,109,111,113,121,122].contains c then some c
  else none

theorem terminal_octal (lo : 49 ≤ c) (hi : c ≤ 55) :
    terminal c = some (c - 48) := ite_eq_left ⟨lo,hi⟩

-- Require a closing slash and no flags. A recording of the
-- accepted body cannot contain a capturing parenthesis.
def body : Text → Option Text
  | [47] => some []
  | 92 :: 117 :: a :: b :: c :: d :: rest => do
    let u ← readWord a b c d
    return u :: (← body rest)
  | 92 :: 59 :: rest => do return 59 :: (← body rest)
  | 92 :: 32 :: rest => do return 32 :: (← body rest)
  | [92,c,47] => (terminal c).map (fun x => [x])
  | u :: rest => do
    guard (plain u)
    return u :: (← body rest)
  | [] => none

def encode : Text → Text
  | [] => []
  | u :: rest => 92 :: 117 :: (word u ++ encode rest)

theorem roundtrip (ok : Text.Valid us) : body (encode us ++ [47]) = some us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have bound := ok u (.head _)
    have rest : Text.Valid us := fun v hit => ok v (.tail _ hit)
    change body (92 :: 117 :: _ :: _ :: _ :: _ :: (encode us ++ [47])) = _
    rw [body,word_exact bound]
    dsimp only [Bind.bind,Option.bind]
    rw [ih rest]
    rfl

def machine (us : Text) : Code :=
  ⟨Test262.RegExpUnicodeLiteral.sequence us,0,false,false,false⟩

def parse : Text → Option Code
  | 47 :: 47 :: _ => none
  | 47 :: 42 :: _ => none
  | 47 :: rest => (body rest).map machine
  | _ => none

def unchanged : Implementation Code := ⟨Original.pattern,parse⟩

def escaped : Implementation Code :=
  ⟨fun q =>
    match body (q.pattern ++ [47]) with
    | some us => encode us
    | none => q.pattern,parse⟩

theorem parses (ok : Text.Valid (u :: us)) :
    parse (wrap (encode (u :: us)) []) = some (machine (u :: us)) := by
  change (body (encode (u :: us) ++ [47])).map machine = _
  rw [roundtrip ok];rfl

def Ambiguous (s : Text) : Prop :=
  let x : Original := ⟨s,[]⟩
  ∃ p, Admitted Same unchanged x p p ∧ Admitted Same escaped x p p ∧
    ∀ slots i, slots i = some x → ∀ proto,
      RegExpDisplay.source proto slots unchanged.render (.object i) = .normal (.primitive (.text s)) ∧
      RegExpDisplay.source proto slots escaped.render (.object i) ≠ .normal (.primitive (.text s))

theorem ambiguous (x : Original)
    (a : Admitted Same unchanged x p p) (b : Admitted Same escaped x p p)
    (different : escaped.render x ≠ x.pattern) (noFlags : x.flags = []) :
    Ambiguous x.pattern := by
  rcases x with ⟨s,f⟩
  cases noFlags
  refine ⟨p,a,b,?_⟩
  intro slots i hit proto
  rw [RegExpDisplay.slot hit,RegExpDisplay.slot hit]
  exact ⟨rfl,fun eq => different (Values.Datum.text.inj (Value.primitive.inj
    (Completion.normal.inj eq)))⟩

end JsProof.Objects.RegExpRenderingChoice
