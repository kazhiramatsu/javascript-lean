import ObjectIntlListInput
import ObjectIntlListReadback
import Test262IntlConstructionSyntax

/-!
Data-conditional ListFormat patterns. Locale metadata does not determine the requested locale. Select by the actual constructor and options. Spanish unit formatting may be context-sensitive outside the checked calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open Intl.StringList (Items)
open Intl.ListParts (Select Position Template Part Parts parts)
open Intl.Options (ascii)

inductive Profile where
  | en | disjunction | short | unit | narrow | largo | corto | estrecho
  deriving Repr, DecidableEq, Lean.ToExpr
inductive Method where
  | format | parts
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .format => "format"
  | .parts => "formatToParts"

inductive Expected where
  | text (value : Text)
  | parts (rows : List (Text × Text))
  deriving Lean.ToExpr, DecidableEq, Repr

structure Trial where
  items : Items
  expected : Expected
  deriving Lean.ToExpr, Repr

structure Program where
  site : Profile
  method : Method
  trials : List Trial
  input : Text
  final : Expected
  deriving Lean.ToExpr, Repr

def Profile.locale : Profile → String
  | .largo | .corto | .estrecho => "es-ES"
  | _ => "en-US"
def Profile.attrs : Profile → List (String × String)
  | .en => []
  | .disjunction => [("type","disjunction")]
  | .short => [("style","short")]
  | .unit => [("type","unit")]
  | .narrow | .estrecho => [("style","narrow"),("type","unit")]
  | .largo => [("style","long"),("type","unit")]
  | .corto => [("style","short"),("type","unit")]

def Profile.gap (site : Profile) (pos : Position) : String :=
  match site with
  | .narrow | .estrecho => " "
  | .unit => ", "
  | .en => if pos = .pair then " and " else if pos = .last then ", and " else ", "
  | .short => if pos = .pair then " & " else if pos = .last then ", & " else ", "
  | .disjunction => if pos = .pair then " or " else if pos = .last then ", or " else ", "
  | .largo => if pos = .pair ∨ pos = .last then " y " else ", "
  | .corto => if pos = .pair then " y " else ", "

def Profile.select (site : Profile) : Select := fun pos _ _ => {between:=ascii (site.gap pos)}
def projected (method : Method) (out : Parts) : Expected :=
  match method with
  | .format => .text ((out.map Part.value).flatten)
  | .parts => .parts (out.map (fun p => (p.kind,p.value)))

/-- Demand a pattern only when the algorithm actually uses it. -/
def Data (site : Profile) (actual : Select) : Bool → Items → Prop
  | _,[] | _,[_] => True
  | outer,a::b::xs =>
    let pos := Intl.ListParts.loc outer (b::xs)
    let tail := parts site.select false (b::xs)
    Data site actual false (b::xs) ∧ actual pos a tail = site.select pos a tail

theorem transfer {site actual outer xs} (ok : Data site actual outer xs) :
    parts actual outer xs = parts site.select outer xs := by
  induction xs generalizing outer with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      rw [Data] at ok
      rw [parts,parts,ih ok.1]
      dsimp only
      rw [ok.2]

end JsProof.Test262.IntlListRender
