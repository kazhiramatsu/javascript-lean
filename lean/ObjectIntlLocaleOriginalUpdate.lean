import ObjectIntlLocaleOriginalOptions

/-!
The constructor canonicalizes the full original language identifier
before replacing any fields. Canonicalization of the new base and its
one declared Unicode keyword occurs only after the override.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOriginal
open Values (Text)
open LanguageId (Entry parse put)
open Options (ascii)
open TagOrder (canonical rules guarded)
open Locales (text)

structure Result where
  root : Entry
  key : Text
  value : Text
  deriving Repr, Lean.ToExpr, DecidableEq

def Result.tag (x : Result) :=
  x.root.render ++ Canonical.suffix [ascii "u",x.key,x.value]

def stable (e : Entry) :=
  TagOrder.stable e ||
  decide (e = ⟨ascii "fr",some (ascii "cyrl"),some (ascii "zz"),[]⟩)

def edit (e : Entry) : Changes → Entry
  | .dated r _ => put e .region (some r)
  | .full l s r _ => put (put (put e .language (some l)) .script (some s)) .region (some r)

def extension : Changes → Text × Text
  | .dated _ c => (ascii "ca",c.map Language.lower)
  | .full _ _ _ n => (ascii "nu",n.map Language.lower)

def newBase (before : Text) (a : Changes) :=
  let root := TagOrder.canonicalBase (edit (parse before) a)
  {root with tail:=TagOrder.sort id root.tail}

def update (s : Text) (a : Changes) : Option Result := do
  guard (!reject s && (TagOrder.prepare s).2.isEmpty)
  let before ← canonical rules s
  guard (valid a)
  let root := newBase before a
  let pair := extension a
  guard (stable root && TagOrder.literal pair.1 [pair.2])
  return ⟨root,pair.1,pair.2⟩

structure Updated (s : Text) (a : Changes) (answer : Result) : Prop where
  initial : ∀ {S : Type} (ops : ArraySearch.Ops S) strings h i p k,
    initialTag ops strings h s (.object i) p k = k s i h
  first : (TagOrder.prepare s).2 = []
  options : ∀ x ∈ a.settings, Visits a.bag x
  fetched : ∀ call, Reads a.bag call (Options.names .locale)
  final : ∃ before, TagOrder.Canonical rules s before ∧
    answer.root = newBase before a ∧ stable answer.root = true ∧
    (answer.key,answer.value) = extension a ∧ TagOrder.literal answer.key [answer.value] = true

theorem updated {s a x} (ok : update s a = some x) : Updated s a x := by
  obtain ⟨early,rest⟩ := guarded ok
  rw [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at early
  obtain ⟨first,original,next⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨fit,rest⟩ := guarded next
  obtain ⟨late,last⟩ := guarded rest
  cases last
  rw [Bool.and_eq_true] at late
  have before := TagOrder.canonicalized original
  exact ⟨fun ops => enters before.string early.1 ops,early.2,visits fit,
    fun call => reads _ call _,first,before,rfl,late.1,rfl,late.2⟩

/-- An override cannot rescue an ill-formed original identifier. -/
theorem unavailable {s : Text} (bad : malformed s = true) (a : Changes) :
    update s a = none := by
  rw [malformed,Bool.and_eq_true] at bad
  rw [update,bad.2];rfl

theorem preserves (e : Entry) (a : Changes) : (edit e a).tail = e.tail := by cases a <;> rfl
theorem clears_aliased_variant (a : Changes) :
    (newBase (ascii "xtg") a).tail = [] ∧ (newBase (ascii "jbo") a).tail = [] := by
  cases a with
  | dated r c => exact ⟨rfl,rfl⟩
  | full l s r n =>
    have clear (e : Entry) (nil : e.tail = []) : (TagOrder.primary e).tail = [] := by
      unfold TagOrder.primary
      split
      · exact nil
      · split
        · exact nil
        · split <;> exact nil
    have erase (e : Entry) (nil : e.tail = []) : (TagOrder.canonicalBase e).tail = [] := by
      simp only [TagOrder.canonicalBase,TagOrder.variant,clear e nil]
      split <;> first | rfl | contradiction | exact clear e nil
    unfold newBase
    dsimp only
    rw [erase _ (preserves _ _ |>.trans (by rfl)),erase _ (preserves _ _ |>.trans (by rfl))]
    exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.LocaleOriginal
