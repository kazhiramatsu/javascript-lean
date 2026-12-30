import Test262IntlListRenderLocale
import Test262IntlInvalidOptionsFrame
import Test262IntlIterableReceiver
import ObjectIntlDigitsAccess

/-!
Fresh intrinsic projection, branded method lookup and ordered GetOption reads. Check the complete two-subtag grammar and casing. The no-alias premise for en-US and es-ES is checked by the host. Service data is a separate parameter to the formatting proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open Intl
open Intl.Digits.Access (literal peek)
open Intl.Options (ascii)
open Intl.StringList.User (text)
open IntlIterable.Access (ready fnId enter)
set_option exponentiation.threshold 4096

def Profile.entries (p : Profile) := p.attrs.map fun kv => (kv.1,text (ascii kv.2))
def Profile.typeName : Profile → String
  | .en | .short => "conjunction"
  | .disjunction => "disjunction"
  | _ => "unit"
def Profile.style : Profile → String
  | .short | .corto => "short"
  | .narrow | .estrecho => "narrow"
  | _ => "long"
def selected (o : Object) (k d : String) :=
  let v := peek o k
  if v = .undef then text (ascii d) else v

def Method.brand : Method → IntlIterable.Method
  | .format => .format
  | .parts => .parts

def shadow (p : Profile) : GeneratorMeta.Store := ⟨[{},literal p.entries],()⟩

structure Called (p : Profile) (m : Method) : Prop where
  intrinsic : IntlConstruction.Selected .list (IntlIterable.Access.before m.brand)
  tag : ∃ lang region, Language.parts (ascii p.locale) = (lang,[region]) ∧
    Language.language lang = true ∧ Language.region region = true ∧
    Canonical.normalized (ascii p.locale) = ascii p.locale
  reads : ∀ invoke, Digits.Access.Walk invoke (shadow p) 1
    (literal p.entries) (Options.names .list)
  defaultMatcher : peek (literal p.entries) "localeMatcher" = .undef
  kind : selected (literal p.entries) "type" "conjunction" = text (ascii p.typeName)
  style : selected (literal p.entries) "style" "long" = text (ascii p.style)
  method : IntlConstruction.access (ready m.brand) 12 (GeneratorMeta.key m.name) (.object fnId)
  isFunction : (ready m.brand).node fnId = some (GeneratorMeta.fn IntlConstruction.functionProto m.name 1)
  entry : ∀ {A : Type} args k, enter (A:=A) (.object 12) args m.brand k = k 12 args (ready m.brand)

theorem called (p : Profile) (m : Method) : Called p m := by
  have site := IntlIterable.Access.receiver m.brand
  have same : m.name = m.brand.name := by cases m <;> rfl
  refine ⟨site.fresh.constructorRead,?_,?_,?_,?_,?_,?_,?_,site.entry⟩
  · refine ⟨(Language.parts (ascii p.locale)).1,
      if p.locale = "es-ES" then ascii "es" else ascii "us",?_,?_,?_,?_⟩
    all_goals cases p <;> kernel_rfl
  · exact fun invoke => Digits.Access.walk invoke rfl rfl (Digits.Access.plain p.entries) _
  · cases p <;> kernel_rfl
  · cases p <;> kernel_rfl
  · cases p <;> kernel_rfl
  · rw [same];exact site.method
  · rw [same];exact site.callable

end JsProof.Test262.IntlListRender
