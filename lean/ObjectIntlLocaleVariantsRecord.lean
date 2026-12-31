import ObjectIntlLocaleVariantsBase

/-!
ECMA-402 §15.1.3. MakeLocaleRecord for ca, co, hc, kf, kn, nu.
Canonical "true" is encoded by a key without a value. Neither an absent
option nor a disabled feature can erase a keyword from the input tag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleVariants
open Values (Text)
open Options (ascii)
open Options.Record (Bag read)
open Preference (Features part)

inductive Key where
  | calendar | collation | cycle | casing | numeric | numbering
  deriving Repr, Lean.ToExpr, DecidableEq

def Key.code : Key → String
  | .calendar => "ca"
  | .collation => "co"
  | .cycle => "hc"
  | .casing => "kf"
  | .numeric => "kn"
  | .numbering => "nu"

def Key.enabled (f : Features) : Key → Bool
  | .casing => f.caseFirst
  | .numeric => f.numeric
  | _ => true

def Key.choices : Key → List String
  | .calendar => ["gregory","japanese"]
  | .collation => ["phonebk","search","standard","emoji"]
  | .cycle => LocaleOptions.cycles
  | .casing => ["true","false","upper","lower"]
  | .numeric => ["true","false"]
  | .numbering => ["latn","jpanfin"]

def Key.setting (b : Bag) : Key → Option Text
  | .calendar => find b .calendar
  | .collation => find b .collation
  | .cycle => find b .cycle
  | .casing => find b .casing
  | .numeric => (Preference.numeric (read b "numeric")).map
      fun n => ascii (if n then "true" else "false")
  | .numbering => find b .numbering

def keys := [Key.calendar,.collation,.cycle,.casing,.numeric,.numbering]
abbrev Keywords := List (Key × Text)

def extract : List Key → List Text → Option Keywords
  | _,[] => some []
  | [],_::_ => none
  | _::_,[_] => none
  | k::ks,w::v::ws =>
    if ascii k.code = w then
      if LocaleOptions.listed k.choices v then
        (extract ks ws).map ((k,v) :: ·)
      else none
    else extract ks (w::v::ws)

def extension : List Text → Option Keywords
  | [] => some []
  | u::w::ws => if u = ascii "u" then extract keys (w::ws) else none
  | [_] => none

def keyword (ks : Keywords) (k : Key) : Option Text :=
  (ks.find? (fun p => decide (p.1 = k))).map Prod.snd

def short (s : Text) := if s = ascii "true" then [] else s

def updatedKey (f : Features) (b : Bag) (ks : Keywords) (k : Key) : Option Text :=
  let input := keyword ks k
  let v := if k.enabled f then (k.setting b).or input else input
  v.map short

theorem unavailable {f k} (no : Key.enabled f k = false) (b ks) :
    updatedKey f b ks k = (keyword ks k).map short := by
  rw [updatedKey,no]; rfl

theorem override {f k} (on : Key.enabled f k = true) {b s}
    (yes : Key.setting b k = some s) (ks) :
    updatedKey f b ks k = some (short s) := by
  rw [updatedKey,on,yes]; rfl

def recognized (b : Bag) := (find b .weekday).isNone &&
  keys.all (fun k => (k.setting b).all (LocaleOptions.listed k.choices))

structure Record where
  base : LanguageId.Entry
  ca : Option Text
  co : Option Text
  order : Preference.Entry
  nu : Option Text
  deriving Repr

def make (f : Features) (b : Bag) (e : LanguageId.Entry) (ks : Keywords) : Record :=
  let get := updatedKey f b ks
  ⟨e,get .calendar,get .collation,⟨get .cycle,get .casing,get .numeric⟩,get .numbering⟩

def Record.render (r : Record) : Text :=
  let extra := part "ca" r.ca ++ part "co" r.co ++ part "hc" r.order.hc ++
    part "kf" r.order.kf ++ part "kn" r.order.kn ++ part "nu" r.nu
  r.base.render ++ (if extra = [] then [] else ascii "-u" ++ extra)

def Record.cases (r : Record) := r.order.get .casing
def Record.numeric (r : Record) := r.order.get .numeric

theorem made_numeric {f : Features} (ready : f.numeric = true)
    {b : Bag} (t : Text) (input : read b "numeric" = Preference.str t)
    (e ks) : (make f b e ks).order.kn =
      some (if Properties.truthy (Preference.str t) then [] else ascii "false") := by
  have v : Key.setting b .numeric =
      some (ascii (if Properties.truthy (Preference.str t) then "true" else "false")) := by
    rw [Key.setting,input,Preference.numeric]
    rfl
  change updatedKey f b ks .numeric = _
  rw [override (show Key.enabled f .numeric = true from ready) v]
  cases Properties.truthy (Preference.str t) <;> rfl

end JsProof.Objects.Intl.LocaleVariants
