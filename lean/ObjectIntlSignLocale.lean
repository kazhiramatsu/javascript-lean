import ObjectIntlSignPattern

/-!
Finite locale data for the ungrouped window. Currency position and the
negative accounting wrapper are resolved separately from sign selection.
An executable preflight checks the regular and accounting patterns on
control arguments outside the scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Sign
open Values (Text)
open Options (ascii)

inductive Site where
  | de | en | ja | ko | zh
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.tag : Site → String
  | .de => "de-DE"
  | .en => "en-US"
  | .ja => "ja-JP"
  | .ko => "ko-KR"
  | .zh => "zh-TW"

def locale (s : Text) : Option Site :=
  [.de,.en,.ja,.ko,.zh].find? (fun loc : Site => decide (s = ascii loc.tag))

theorem locale_ok {s site} (ok : locale s = some site) : s = ascii site.tag := by
  have found := List.find?_some ok
  exact of_decide_eq_true found

structure Data where
  dot : Text
  usd : Text
  trailing : Bool
  parentheses : Bool
  nan : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def profile (l : Site) : Data :=
  ⟨if l = .de then [44] else [46],
   if l = .ko ∨ l = .zh then [85,83,36] else [36],
   decide (l = .de),decide (l ≠ .de),
   if l = .zh then [38750,25976,20540] else [78,97,78]⟩

abbrev Piece := Text × Text
abbrev Parts := List Piece
def part (name : String) (v : Text) : Piece := (ascii name,v)
def literal (n : Nat) := part "literal" [n]

def numeral (d : Data) (body : Round.Body) : Parts :=
  part "integer" body.whole ::
    if body.fraction = [] then [] else
      [part "decimal" d.dot,part "fraction" body.fraction]

def middle (d : Data) (s : Style) : Operand → Parts
  | .finite b n => numeral d ((raw s (n.decimal b)).layout 1 false)
  | .infinity _ => [part "infinity" [8734]]
  | .nan => [part "nan" d.nan]

def priced (d : Data) (s : Style) (ps : Parts) :=
  let unit := part "currency" d.usd
  if s = .dollars then
    if d.trailing then ps ++ [literal 160,unit] else unit :: ps
  else ps

def decorate (d : Data) (s : Style) (p : Pattern) (ps : Parts) : Parts :=
  match p with
  | .zero => ps
  | .positive => part "plusSign" [43] :: ps
  | .negative =>
    if s = .dollars ∧ d.parentheses then literal 40 :: (ps ++ [literal 41])
    else part "minusSign" [45] :: ps

def partition (d : Data) (s : Style) (m : Display) (x : Operand) : Parts :=
  decorate d s (pick m (category s x)) (priced d s (middle d s x))

def format (d : Data) (s : Style) (m : Display) (x : Operand) : Text :=
  (partition d s m x).flatMap Prod.snd

theorem hidden (d : Data) (s : Style) (n : Magnitude) (b c : Bool)
    (same : raw s (n.decimal b) = raw s (n.decimal c)) :
    partition d s .never (.finite b n) = partition d s .never (.finite c n) := by
  unfold partition
  rw [pick,pick,middle,middle,same]

theorem zeroes (d : Data) (s : Style) :
    partition d s .negative (.finite true .zero) = partition d s .negative (.finite false .zero) ∧
    partition d s .exceptZero (.finite true .tiny) = partition d s .exceptZero (.finite false .zero) := by
  cases s <;> exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.Sign
