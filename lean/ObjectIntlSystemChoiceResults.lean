import ObjectIntlSystemChoiceLoop

/-!
Each selected string reaches an independent resolvedOptions result.
The default-locale matcher is stable across these requests and shares
one numbering-system catalog. It need not support either candidate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemChoice
open Values (Text)
open Numeral (Catalog resolve Readback readback)
open Options (field ascii)
open CollatorRequested (Base fresh)
open ArrayCallback.DenseFilter (Filtered)
open Locales (text)

structure Trial (b : Base) (d : Catalog) (ext opt : Option Text) (v : Text) : Prop where
  returned : (resolve d ⟨b.tag,ext,opt⟩).system = v
  fields : ∀ h, Readback h (resolve d ⟨b.tag,ext,opt⟩)
  writes : ∀ x, opt = some x → ∀ call,
    Set call (fresh Options.Record.ordinary) 1 (field "numberingSystem") (text x) (.object 1) 2
      (.normal true,fresh (bag x)) ∧
    Get call (fresh (bag x)) 1 (field "numberingSystem") (.object 1) 1
      (.normal (text x),fresh (bag x))

theorem trial {b d ext opt v} (ok : (resolve d ⟨Base.tag b,ext,opt⟩).system = v) :
    Trial b d ext opt v :=
  ⟨ok,fun h => readback h _,fun x _ => assignment x⟩

def candidates (b : Base) (d : Catalog) (x : Kind) :=
  resolve d ⟨b.tag,some x.name,none⟩

structure Discovery (b : Base) (d : Catalog) : Prop where
  helper : CurrencyBase.getLocaleBaseName b.tag = some b.tag
  source : ∀ x, Tag b x
  decision : ∀ x h, Readback h (candidates b d x) ∧
    ((candidates b d x).system = x.name ↔ d.supports x.name = true)
  selected : ∀ (call : Calls Unit) (fn : ObjectId) (h : Heap Unit) (i : ObjectId) (p : Option ObjectId),
    h.node i = some (ArrayCallback.Dense.buffer p (items choices)) →
    ∃ t, Filtered call h t i fn (callback d b) p (items choices) (items (available d))

theorem discoveryProof (b : Base) (d : Catalog) : Discovery b d :=
  ⟨CollatorRequested.helper b,tag b,fun _ _ => ⟨readback _ _,via _ _⟩,
    fun call fn _ _ _ => filtered d b call fn⟩

structure Casing (b : Base) (d : Catalog) (x : Kind) : Prop where
  called : includes d x = d.supports x.name
  inside : includes d x = true →
    Language.parts (b.tag ++ x.suffix) = pieces b x ∧ Trial b d (some x.name) none x.name

theorem casing (b : Base) (d : Catalog) (x : Kind) : Casing b d x :=
  ⟨includes_iff d x,fun yes =>
    ⟨(tag b x).mixed,trial ((via _ _).mpr ((includes_iff d x).symm.trans yes))⟩⟩

def supports (d : Catalog) (b : Base) := (discovery d b).foldl appendDistinct []

structure Matrix (b : Base) (d : Catalog) : Prop where
  option : ∀ x ∈ names d, Trial b d none (some x) x
  included : supports d b = names d
  tagged : ∀ x ∈ supports d b, Trial b d (some x) none x
  changed : ∀ x ∈ supports d b, ∀ y, lastOther (names d) x = some y →
    y ≠ x ∧ y ∈ names d ∧ Trial b d (some y) (some x) x

theorem picked {x y : Text} {xs : List Text} (ok : lastOther xs x = some y) :
    y ≠ x ∧ y ∈ xs := by
  have go (xs : List Text) (r : Option Text)
      (got : xs.foldl (fun k z => if equal z x then k else some z) r = some y) :
      r = some y ∨ (y ≠ x ∧ y ∈ xs) := by
    induction xs generalizing r with
    | nil => exact .inl got
    | cons z zs ih =>
      rw [List.foldl_cons] at got
      rcases ih _ got with found | ⟨ne,mem⟩
      · split at found
        · exact .inl found
        next h =>
          cases found
          exact .inr ⟨fun eq => h (decide_eq_true (congrArg text eq)),.head _⟩
      · exact .inr ⟨ne,.tail _ mem⟩
  exact (go xs none ok).resolve_left (by intro bad;cases bad)

theorem matrix (b : Base) (d : Catalog) : Matrix b d := by
  have included : supports d b = names d := deduplicated d b
  refine ⟨fun _ m => trial (override (kept m) b _),included,?_,?_⟩
  · rw [included]
    exact fun _ m => trial ((via _ _).mpr (kept m))
  · rw [included]
    exact fun _ m _ h => ⟨(picked h).1,(picked h).2,trial (override (kept m) b _)⟩

theorem both {d : Catalog} (a : d.supports Kind.latin.name = true)
    (b : d.supports Kind.arabic.name = true) :
    lastOther (names d) Kind.arabic.name = some Kind.latin.name ∧
    lastOther (names d) Kind.latin.name = some Kind.arabic.name := by
  unfold names available choices
  rw [List.filter_cons,List.filter_cons,List.filter_nil,a,b]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.SystemChoice
