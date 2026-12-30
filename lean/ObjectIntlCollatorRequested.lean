import ObjectIntlCollatorKeysRead
import ObjectIntlCurrencyBaseTag
import ObjectStringSearch

/-!
ECMA-402 §§9.2.7, 10.2.3. Coalescing an empty Unicode type and
the explicit true type must not depend on the position of a second key.
The selected locale itself is data. Both answers for the unrelated
phonebook tailoring are permitted at every admitted base.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorRequested
open Values (Text Number)
open Options (ascii)
open CollatorKeys
open Numeral (Catalog Pick stage revise)

/-- Alias-free and extension-free default locales. -/
inductive Base where
  | english | us | britain | german | germany
  deriving Repr, Lean.ToExpr, DecidableEq

def Base.tag : Base → Text
  | .english => ascii "en" | .us => ascii "en-US" | .britain => ascii "en-GB"
  | .german => ascii "de" | .germany => ascii "de-DE"

theorem helper (b : Base) : CurrencyBase.getLocaleBaseName b.tag = some b.tag :=
  CurrencyBase.base (by cases b <;> rfl)

structure Extension where
  last : Bool
  explicitType : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Extension.fields (e : Extension) : List Text :=
  let co := [ascii "co",ascii "phonebk"]
  let kn := ascii "kn" :: (if e.explicitType then [ascii "true"] else [])
  ascii "u" :: (if e.last then co ++ kn else kn ++ co)

def Extension.suffix (e : Extension) : Text :=
  let co := ascii "-co-phonebk"
  let kn := ascii "-kn" ++ (if e.explicitType then ascii "-true" else [])
  ascii "-u" ++ (if e.last then co ++ kn else kn ++ co)

def appended (b : Base) (tail : List Text) :=
  let parts := Language.parts b.tag
  (parts.1,parts.2 ++ tail)

theorem distinctKeys (b : Base) (e : Extension) :
    Language.parts (b.tag ++ e.suffix) = appended b e.fields := by
  cases e with | mk r t => cases r <;> cases t <;> cases b <;> rfl

/-- Project the two relevant fields in either order, replacing the
missing type with the true keyword. -/
def keyword (k : Text) : List Text → Option Text
  | _u::ts =>
    match ts.dropWhile (fun x => decide (x ≠ k)) with
    | [] => none
    | [_] => some (ascii "true")
    | _::x::_ => some (if x.length = 2 then ascii "true" else x)
  | [] => none

theorem values (e : Extension) :
    keyword (ascii "kn") e.fields = some (ascii "true") ∧
    keyword (ascii "co") e.fields = some (ascii "phonebk") := by
  cases e with | mk r t => cases r <;> cases t <;> exact ⟨rfl,rfl⟩

theorem supported {row : Catalog} {x} (ok : row.supports x = true) :
    pick row (some x) none = ⟨x,true⟩ := by
  rw [pick,stage,ite_eq_left ok]; rfl

def combine (base : Text) (co kn : Pick) : Text :=
  let left := if co.retained then ascii "-co-" ++ co.system else []
  let right := if kn.retained then ascii "-kn" ++
    (if kn.system = ascii "true" then [] else 45::kn.system) else []
  if co.retained || kn.retained then base ++ (ascii "-u" ++ (left ++ right)) else base

def result (b : Base) (e : Extension) (d : Data) : Answer :=
  let l := d.best b.tag
  let co := pick (d.rows .sort l .co) (keyword (ascii "co") e.fields) none
  let kn := pick (d.rows .sort l .kn) (keyword (ascii "kn") e.fields) none
  ⟨combine l co kn,present .kn kn.system⟩

def rendered (b : Base) (phone : Bool) :=
  b.tag ++ ascii (if phone then "-u-co-phonebk-kn" else "-u-kn")

structure Numeric (d : Data) (b : Base) : Prop where
  best : d.best b.tag = b.tag
  has : (d.rows .sort b.tag .kn).supports (ascii "true") = true

def tailoring (b : Base) (d : Data) :=
  (d.rows .sort b.tag .co).supports (ascii "phonebk")

theorem selected {b d} (ok : Numeric d b) (e : Extension) :
    result b e d = ⟨rendered b (tailoring b d),.flag true⟩ := by
  unfold result tailoring
  dsimp only
  rw [ok.best,(values e).1,(values e).2,supported ok.has]
  rw [pick,stage]
  cases phone : (d.rows .sort b.tag .co).supports (ascii "phonebk") <;> rfl

end JsProof.Objects.Intl.CollatorRequested
