import ObjectIntlLocaleVariantsRecord
import ObjectIntlLocaleLikelyCall

/-!
Initialize and observe a fresh Intl.Locale. Each getter uses the
post-override record, requires the locale brand and preserves the heap.
The optional caseFirst and numeric accessors are guarded by HasProperty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleVariants
open Values (Text)
open Preference (Features str)
open Options.Record (Bag)
open LocaleGetterOrder (Slot)

def primary (e : LanguageId.Entry) : LanguageId.Entry :=
  {e with tail:=e.tail.takeWhile Language.variant}

def keywordTail (e : LanguageId.Entry) := e.tail.dropWhile Language.variant

def build (f : Features) (s : Text) (xs : Input) : Option Record :=
  let e := LanguageId.parse s
  let b := bag xs
  if !Language.rejected s && checked b && recognized b then
    match updateId (primary e) b, extension (keywordTail e) with
    | some base, some ks => some (make f b base ks)
    | _,_ => none
  else none

inductive Initialized (f : Features) (s : Text) (xs : Input) : Record → Prop where
  | done {base ks} :
    Language.rejected s = false →
    Obtained (bag xs) →
    recognized (bag xs) = true →
    Updated (primary (LanguageId.parse s)) (bag xs) base →
    extension (keywordTail (LanguageId.parse s)) = some ks →
    Initialized f s xs (make f (bag xs) base ks)

theorem built {f s xs r} (ok : build f s xs = some r) : Initialized f s xs r := by
  unfold build at ok
  dsimp only at ok
  split at ok
  next fit =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at fit
    split at ok
    next base ks hb hk =>
      cases ok
      exact .done fit.1.1 (obtained fit.1.2) fit.2 (updated hb) hk
    next => contradiction
  next => contradiction

inductive Site where
  | showTag | baseName | get (s : Slot)
  deriving Lean.ToExpr, Repr, DecidableEq

def Site.available (f : Features) : Site → Bool
  | .get .numeric => f.numeric
  | .get (.field .casing) => f.caseFirst
  | _ => true

def maybe (s : Option Text) := (s.map str).getD .undef

def observe (r : Record) : Site → Value
  | .showTag => str r.render
  | .baseName => str r.base.render
  | .get .numeric => r.numeric
  | .get (.field k) =>
    match k with
    | .language => str r.base.language
    | .script => maybe (r.base.script.map LanguageId.title)
    | .region => maybe (r.base.region.map (List.map Canonical.upper))
    | .variants => maybe (suffix r.base.tail)
    | .calendar => maybe r.ca
    | .collation => maybe r.co
    | .weekday => .undef
    | .cycle => r.order.get .cycle
    | .casing => r.cases
    | .numbering => maybe r.nu

def get (r : Record) (q : Site) {S} (slots : Slots) (v : Value) (h : Heap S) :=
  enter slots Service.locale.name v [] h fun _ _ t =>
    some (.normal (observe r q),t)

structure Fresh {S} (h : Heap S) (p : ObjectId) (t : Heap S) : Prop where
  allocated : h.node h.nodes.length = none
  parent : t.node h.nodes.length = some {prototype:=some p}
  retained : ∀ i o, h.node i = some o → t.node i = some o

def ReadFresh (r : Record) (q : Site) (answer : Value) : Prop :=
  ∀ {S} (slots : Slots) (h : Heap S) (p : ObjectId),
    Fresh h p (Info.allocated p h).2 ∧
    get r q (register slots h.nodes.length .locale) (.object h.nodes.length)
      (Info.allocated p h).2 = some (.normal answer,(Info.allocated p h).2)

theorem readFresh (r q) : ReadFresh r q (observe r q) := by
  intro S slots h p
  refine ⟨⟨
    (h.allocate_fresh {prototype := some p}), (h.node_allocate _),
      (fun _ _ hit => Heap.allocate_preserves hit _)⟩,?_⟩
  rw [get,accepts (initialized_here slots _ .locale)]

end JsProof.Objects.Intl.LocaleVariants
