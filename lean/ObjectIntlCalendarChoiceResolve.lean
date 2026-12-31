import ObjectIntlKeywordValue
import ObjectIntlNumeral

/-!
The ca projection of ECMA-402 §9.2.7 reuses the same priority
operator as nu. An unavailable explicit option leaves any supported
extension intact. The era/monthCode proposal §§1.1.1 and 3.1.1 has
the narrower table and a separate post-resolution fallback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CalendarChoice
open Values (Text)
open Options (ascii)
open Numeral (Catalog Pick)
open Catalogue (supported)

def en := ascii "en"
def gregory := ascii "gregory"
def islamic := ascii "islamic"
def tabular := ascii "islamic-tbla"
def rgsa := ascii "islamic-rgsa"
def hebrew := ascii "hebrew"
def tag (id : Text) := ascii "en-u-ca-" ++ id
def canonical := Keyword.canonical .calendar

structure Query where
  ext : Option Text
  opt : Option Text
  deriving Repr, Lean.ToExpr

def Query.raw (q : Query) := (q.ext.map tag).getD en

def Query.clean (q : Query) : Numeral.Request :=
  ⟨en,q.ext.map canonical,q.opt.map canonical⟩

structure Answer where
  locale : Text
  calendar : Text
  deriving Repr, Lean.ToExpr

def calendarOf (proposal : Bool) (x : Text) :=
  if proposal && decide (x = islamic) then tabular else x

def determined (proposal : Bool) (p : Pick) : Answer :=
  ⟨if p.retained then tag p.system else en,calendarOf proposal p.system⟩

def resolve (d : Catalog) (proposal : Bool) (q : Query) :=
  determined proposal (Numeral.choose d q.clean)

def draft : Catalog := ⟨gregory,fun x => supported x Catalogue.Era.expected,by rfl⟩
def deployed : Catalog := ⟨gregory,fun x => supported x Catalogue.Era.engine,by rfl⟩

structure English (sample host : Catalog) (q : Query) : Prop where
  default : host.defaultSystem = sample.defaultSystem
  extension : ∀ id, q.clean.extension = some id → host.supports id = sample.supports id
  option : ∀ id, q.clean.option = some id → host.supports id = sample.supports id

theorem compatible {d host q} (data : English d host q) (proposal) :
    resolve host proposal q = resolve d proposal q := by
  have agree : Numeral.stage host q.clean.extension = Numeral.stage d q.clean.extension := by
    cases x : q.clean.extension with
    | none => exact congrArg (fun t => Pick.mk t false) data.default
    | some e => rw [Numeral.stage,Numeral.stage,data.default,data.extension e x]
  unfold resolve Numeral.choose
  rw [agree]
  cases h : q.clean.option with
  | none => rfl
  | some op => rw [Numeral.revise,Numeral.revise,data.option op h]

theorem ignored {host : Catalog} {opt}
    (missing : host.supports (canonical opt) = false) (e proposal) :
    resolve host proposal ⟨e,some opt⟩ = resolve host proposal ⟨e,none⟩ := by
  let p := Numeral.stage host (e.map canonical)
  change determined proposal (Numeral.revise host p (some (canonical opt))) = determined proposal p
  rw [Numeral.revise,ite_eq_right (fun h => Bool.noConfusion (missing.symm.trans h.2))]

theorem mayRecode :
    resolve deployed true ⟨none,some islamic⟩ = ⟨en,tabular⟩ ∧
    resolve deployed true ⟨some islamic,none⟩ = ⟨tag islamic,tabular⟩ ∧
    resolve draft true ⟨none,some islamic⟩ = ⟨en,gregory⟩ := by
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Intl.CalendarChoice
