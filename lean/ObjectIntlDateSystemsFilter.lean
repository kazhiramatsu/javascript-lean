import ObjectIntlSystemChoiceResults
import ObjectIntlCalendarChoiceSteps

/-!
The ca projection of ResolveLocale has the same decision as
nu, with different source tags, dynamic property names and readback.
The callback can share the Boolean operation because it observes
only the selected type. Keep both results on their proper objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateSystems
open Values (Text)
open Options (ascii field)
open Numeral (Catalog)
open CollatorRequested (Base appended fresh)
open CalendarChoice (Answer Result readback)
open Locales (text)
open SystemChoice (callback appendDistinct lastOther)
open ArrayCallback.DenseFilter (keep Filtered execute)

inductive Kind where
  | gregory | chinese
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.name : Kind → Text
  | .gregory => ascii "gregory"
  | .chinese => ascii "chinese"

def Kind.suffix : Kind → Text
  | .gregory => ascii "-u-ca-Gregory"
  | .chinese => ascii "-u-ca-CHINESE"

def tag (b : Base) (v : Text) := b.tag ++ (ascii "-u-ca-" ++ v)
def pieces (b : Base) (x : Kind) := appended b [ascii "u",ascii "ca",x.name]

structure Tag (b : Base) (x : Kind) : Prop where
  option : LocaleOptions.inType x.name = true
  id : CalendarChoice.canonical x.name = x.name
  request : Language.parts (tag b x.name) = pieces b x
  mixed : Language.parts (b.tag ++ x.suffix) = pieces b x

theorem parsed (b : Base) (x : Kind) : Tag b x := by
  cases b <;> cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩

def result (b : Base) (d : Catalog) (ext opt : Option Text) : Answer :=
  let p := Numeral.choose d ⟨b.tag,ext,opt⟩
  ⟨if p.retained then tag b p.system else b.tag,p.system⟩

theorem via (b : Base) (d : Catalog) (x : Text) :
    (result b d (some x) none).calendar = x ↔ d.supports x = true :=
  SystemChoice.via _ _

theorem called (b : Base) (d : Catalog) (x : Text) :
    callback d b (text x) = ArrayCallback.boolean (ArraySearch.equal .indexOf
      (text (result b d (some x) none).calendar) (text x)) := rfl

def order := [Kind.gregory,.chinese]
def available (d : Catalog) := order.filter fun x => d.supports x.name
def items (xs : List Kind) := xs.map fun x => text x.name

theorem retained (d : Catalog) (b : Base) :
    (items order).filter (keep (callback d b)) = items (available d) := by
  change [text Kind.gregory.name,text Kind.chinese.name].filter _ = _
  rw [List.filter_cons,List.filter_cons,SystemChoice.keeps,SystemChoice.keeps]
  unfold available order
  rw [List.filter_cons,List.filter_cons]
  cases d.supports Kind.gregory.name <;> cases d.supports Kind.chinese.name <;> rfl

structure Discovery (b : Base) (d : Catalog) : Prop where
  source : ∀ x, Tag b x
  query : ∀ (x : Kind) h, CalendarChoice.Result h (result b d (some x.name) none)
  value : ∀ x : Kind, (result b d (some x.name) none).calendar = x.name ↔ d.supports x.name = true
  closure : ∀ x : Kind, callback d b (text x.name) = ArrayCallback.boolean (ArraySearch.equal .indexOf
      (text (result b d (some x.name) none).calendar) (text x.name))
  selected : ∀ (call : Calls Unit) (fn : ObjectId) (h : Heap Unit) (i : ObjectId) (p : Option ObjectId),
    h.node i = some (ArrayCallback.Dense.buffer p (items order)) →
    ∃ t, Filtered call h t i fn (callback d b) p (items order) (items (available d))

theorem discovery (b : Base) (d : Catalog) : Discovery b d := by
  refine ⟨parsed b,fun _ _ => readback _ _,fun _ => via _ _ _,fun _ => called _ _ _,?_⟩
  intro call fn h i p actual
  rw [← retained d b]
  exact execute call fn _ actual (by change 2 ≤ Arrays.maxLength;decide)

end JsProof.Objects.Intl.DateSystems
