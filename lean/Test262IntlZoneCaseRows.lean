import ObjectIntlZoneCaseFirst

/-!
Check each ordinary double-quoted literal separately. A newline is
mandatory after every entry, including comments. This excludes line
continuations, array holes, escapes and premature closing delimiters.
The source theorem receives the exact rendering and its ordered keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlZoneCase
open Values (Text Number)
open Objects


open Intl.ZoneCase
open Intl.Options (ascii)
open Intl.Catalogue (Zone Zones)

inductive Cell
  | trivia (line : String)
  | name (id : String)
  deriving Repr, Lean.ToExpr

def symbol (c : Char) : Bool :=
  c.isAlphanum || c = '/' || c = '-' || c = '_' || c = '+'

def nameOK (id : String) : Bool :=
  (bytes id).all symbol && suitable (ascii id)

def Cell.safe : Cell → Bool
  | .trivia line =>
    match bytes line with
    | [] => true
    | ' '::' '::'/'::'/'::cs => cs.all fun c => c.toNat ≥ 32 && c.toNat ≤ 126
    | _ => false
  | .name id => nameOK id

def lineOf : Cell → String
  | .trivia s => s ++ "\n"
  | .name k => "  \"" ++ k ++ "\",\n"

def render : List Cell → String
  | [] => ""
  | c::cs => lineOf c ++ render cs

def keys : List Cell → List Text
  | [] => []
  | .trivia _ :: cs => keys cs
  | .name k :: cs => ascii k :: keys cs

inductive Written : String → List Text → Prop
  | leaf (cells : List Cell) : cells.all Cell.safe = true → Written (render cells) (keys cells)
  | pair {a b xs ys} : Written a xs → Written b ys → Written (a++b) (xs++ys)

def Suitable (xs : List Text) := ∀ k ∈ xs, suitable k = true

theorem suitableLeaf {cs : List Cell} (ok : cs.all Cell.safe = true) : Suitable (keys cs) := by
  induction cs with
  | nil => intro k h; cases h
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases c with
    | trivia => exact ih ok.2
    | name id =>
      intro k h
      rcases List.mem_cons.mp h with rfl|t
      · exact (Bool.and_eq_true _ _).mp ok.1 |>.2
      · exact ih ok.2 k t

theorem suitableWritten {s xs} (written : Written s xs) : Suitable xs := by
  induction written with
  | leaf cs ok => exact suitableLeaf ok
  | pair _ _ left right =>
    intro k h
    rcases List.mem_append.mp h with m|m
    · exact left k m
    · exact right k m

structure Block where
  body : String
  labels : List Text
  tree : Written body labels

def leaf (cs : List Cell) (ok : cs.all Cell.safe = true) : Block :=
  ⟨_,_,.leaf cs ok⟩

def join (a b : Block) : Block :=
  ⟨_,_,.pair a.tree b.tree⟩

end JsProof.Test262.IntlZoneCase
