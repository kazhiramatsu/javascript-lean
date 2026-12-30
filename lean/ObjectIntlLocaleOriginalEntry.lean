import ObjectIntlLocaleOriginalVariants

/-!
The initial tag is checked before any option read. Coercing undefined
allocates a fresh empty object. An object bag is retained by identity.
Any callback for the later steps gives exactly the same RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOriginal
open Values (Text)
open Locales (text)
open Outcome (after)

variable {S : Type}
def initialTag (ops : ArraySearch.Ops S) (strings : Strings.Ops S) (h : Heap S)
    (s : Text) (options : Value) (proto : ObjectId)
    (resume : Text → ObjectId → Heap S → Option (Outcome S Value)) :=
  after (Strings.toText strings h (text s)) fun raw t =>
    after (LocaleEntry.prepare ops t options) fun i u =>
      if reject raw then some (LocaleEntry.range proto u)
      else resume raw i u

def malformed (s : Text) := Strings.allowed s && reject s

structure RangeFailure (s : Text) : Prop where
  contradiction : ¬ Necessary s
  omitted : ∀ {S : Type} (ops : ArraySearch.Ops S) strings h p k,
    initialTag ops strings h s .undef p k =
      some (LocaleEntry.range p (h.allocate {}).2)
  supplied : ∀ {S : Type} (ops : ArraySearch.Ops S) strings h i p k,
    initialTag ops strings h s (.object i) p k = some (LocaleEntry.range p h)
  fresh : ∀ {S : Type} (h : Heap S), h.node h.nodes.length = none
  newPrototype : ∀ {S : Type} (h : Heap S) p,
    (LocaleEntry.range p h).2.node h.nodes.length = some {prototype:=some p}

theorem before_options {s} (bad : malformed s = true) : RangeFailure s := by
  rw [malformed,Bool.and_eq_true] at bad
  refine ⟨excluded bad.2,?_,?_,fun h => Heap.allocate_fresh h {},fun h p => h.node_allocate _⟩
  · intro S ops strings h p k
    have emitted : Strings.toText strings h (text s) = some (.normal s,h) :=
      Strings.coerce_iff.mpr (LocaleSlot.primitive strings h bad.1)
    rw [initialTag,emitted]
    change (if reject s then some _ else _) = _
    rw [bad.2];rfl
  · intro S ops strings h i p k
    have emitted : Strings.toText strings h (text s) = some (.normal s,h) :=
      Strings.coerce_iff.mpr (LocaleSlot.primitive strings h bad.1)
    rw [initialTag,emitted]
    change (if reject s then some _ else _) = _
    rw [bad.2];rfl

theorem enters {s} (ready : Strings.allowed s = true) (valid : reject s = false)
    (ops : ArraySearch.Ops S) strings h i p k :
    initialTag ops strings h s (.object i) p k = k s i h := by
  have emitted : Strings.toText strings h (text s) = some (.normal s,h) :=
    Strings.coerce_iff.mpr (LocaleSlot.primitive strings h ready)
  rw [initialTag,emitted]
  change (if reject s then some _ else _) = _
  rw [valid]; rfl

end JsProof.Objects.Intl.LocaleOriginal
