import ObjectIntlCollatorKeysRead
import ObjectIntlPrototypeTaintResolve
import ObjectArraySearchProbe

/-!
ECMA-402 10.1.1, 10.2.3, 10.3.2. A default sort Collator
uses the null co sentinel, variant sensitivity and the selected locale's
punctuation default. Both optional extension slots can be hidden.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorResolved
open Values (Text)
open Options (ascii field)
open Locales (text)
open Preference (flag Features)
open CollatorKeys

inductive Casing where
  | upper | lower | off
  deriving Repr, Lean.ToExpr, DecidableEq

def Casing.name : Casing → Text
  | .upper => ascii "upper" | .lower => ascii "lower" | .off => ascii "false"

structure Defaults where
  locale : Text
  punctuation : Bool
  numeric : Option Bool
  casing : Option Casing
  deriving Repr, Lean.ToExpr

inductive Row where
  | locale | usage | sensitivity | punctuation | collation | numeric | first
  deriving Repr, Lean.ToExpr, DecidableEq

def Row.name : Row → String
  | .locale => "locale" | .usage => "usage" | .sensitivity => "sensitivity"
  | .punctuation => "ignorePunctuation" | .collation => "collation"
  | .numeric => "numeric" | .first => "caseFirst"

def mandatory : List Row := [.locale,.usage,.sensitivity,.punctuation,.collation]
def schedule := mandatory ++ [.numeric,.first]

def Row.read (s : Defaults) : Row → Option Value
  | .locale => some (text s.locale)
  | .usage => some (text (Usage.sort.label))
  | .sensitivity => some (text (ascii "variant"))
  | .punctuation => some (flag s.punctuation)
  | .collation => some (present .co []).value
  | .numeric => s.numeric.map flag
  | .first => s.casing.map (fun k => text k.name)

def build (s : Defaults) (r : Object) (k : Row) : Object :=
  match k.read s with
  | some v => r.put (field k.name) (.fresh v)
  | none => r

def record (s : Defaults) := schedule.foldl (build s) Options.Record.ordinary

theorem slot (s : Defaults) (k : Row) :
    (record s).own (field k.name) = (k.read s).map Descriptor.fresh := by
  obtain ⟨name,punct,n,c⟩ := s
  cases n <;> cases c <;> cases k <;> rfl

structure Matches (s : Defaults) (m : Features) (d : Data) : Prop where
  best : d.best s.locale = s.locale
  numeric : (Row.numeric.read s) = if m.numeric then
    some (d.result .sort s.locale .kn none none).value.value else none
  casing : (Row.first.read s) = if m.caseFirst then
    some (d.result .sort s.locale .kf none none).value.value else none

theorem resolved {s m d} (ok : Matches s m d) :
    d.result .sort s.locale .co none none = ⟨s.locale,.string (ascii "default")⟩ ∧
    Row.numeric.read s = (if m.numeric then
      some (d.result .sort s.locale .kn none none).value.value else none) ∧
    Row.first.read s = (if m.caseFirst then
      some (d.result .sort s.locale .kf none none).value.value else none) :=
  ⟨by rw [plain,ok.best],ok.numeric,ok.casing⟩

def index (v : Value) : List Value → Option Nat
  | [] => none
  | x::xs => if ArraySearch.equal .indexOf v x then some 0
    else (index v xs).map Nat.succ

def numerics : List Value := [flag true,flag false]
def casesList : List Value := [Casing.upper,.lower,.off].map fun k => text k.name

structure Content (s : Defaults) : Prop where
  canonical : PrototypeTaint.Default s.locale
  punctuation : Row.punctuation.read s = some (flag false)
  collation : Row.collation.read s = some (text (ascii "default"))
  noSearch : text (ascii "default") ≠ text (ascii "search")
  noStandard : text (ascii "default") ≠ text (ascii "standard")
  head : ∀ more, index (text (ascii "default")) (text (ascii "default")::more) = some 0
  numeric : ∀ v, Row.numeric.read s = some v → (index v numerics).isSome = true
  first : ∀ v, Row.first.read s = some v → (index v casesList).isSome = true

theorem contents {s} (language : PrototypeTaint.accepted (Defaults.locale s) = true)
    (punct : s.punctuation = false) : Content s := by
  obtain ⟨tag,p,n,c⟩ := s
  cases punct
  refine ⟨PrototypeTaint.recognized language,rfl,rfl,by decide,by decide,fun _ => rfl,?_,?_⟩
  · intro x hx
    cases n with
    | none => cases hx
    | some b => cases hx;cases b <;> rfl
  · intro x hx
    cases c with
    | none => cases hx
    | some k => cases hx;cases k <;> rfl

end JsProof.Objects.Intl.CollatorResolved
