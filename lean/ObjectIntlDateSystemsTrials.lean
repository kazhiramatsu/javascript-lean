import ObjectIntlDateSystemsLoops

/-!
All calendar callbacks, including last-other selection, are
paired with concrete resolution and fresh snapshots. Dense filter
uses the callback's projected Boolean return value. Separate
temporary formatters do not mutate the input arrays.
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

structure Trial (b : Base) (d : Catalog) (ext opt : Option Text) (v : Text) : Prop where
  returned : (result b d ext opt).calendar = v
  fields : ∀ h, CalendarChoice.Result h (result b d ext opt)
  writes : ∀ x, opt = some x → ∀ call,
    Set call (fresh Options.Record.ordinary) 1 (field "calendar") (text x) (.object 1) 2
      (.normal true,fresh (bag x)) ∧
    Get call (fresh (bag x)) 1 (field "calendar") (.object 1) 1
      (.normal (text x),fresh (bag x))

theorem trial {b d ext opt v} (ok : (result b d ext opt).calendar = v) :
    Trial b d ext opt v :=
  ⟨ok,fun h => readback h _,fun x _ => assignment x⟩

structure Casing (b : Base) (d : Catalog) (x : Kind) : Prop where
  called : includes d x = d.supports x.name
  inside : includes d x = true →
    Language.parts (b.tag ++ x.suffix) = pieces b x ∧ Trial b d (some x.name) none x.name

theorem casing (b : Base) (d : Catalog) (x : Kind) : Casing b d x :=
  ⟨includes_iff d x,fun yes =>
    ⟨(parsed b x).mixed,trial ((via _ _ _).mpr ((includes_iff d x).symm.trans yes))⟩⟩

def supports (d : Catalog) (b : Base) := (direct d b).foldl appendDistinct []

structure Matrix (b : Base) (d : Catalog) : Prop where
  option : ∀ x ∈ names d, Trial b d none (some x) x
  included : supports d b = names d
  tagged : ∀ x ∈ supports d b, Trial b d (some x) none x
  changed : ∀ x ∈ supports d b, ∀ y, lastOther (names d) x = some y →
    y ≠ x ∧ y ∈ names d ∧ Trial b d (some y) (some x) x

theorem matrix (b : Base) (d : Catalog) : Matrix b d := by
  have included : supports d b = names d := deduplicated d b
  refine ⟨fun _ m => trial (SystemChoice.override (kept m) b _),included,?_,?_⟩
  · rw [included]
    exact fun _ m => trial ((via _ _ _).mpr (kept m))
  · rw [included]
    exact fun _ m _ h => ⟨(SystemChoice.picked h).1,(SystemChoice.picked h).2,
      trial (SystemChoice.override (kept m) b _)⟩

def Full (nu ca : Catalog) :=
  nu.supports SystemChoice.Kind.latin.name = true ∧
  nu.supports SystemChoice.Kind.arabic.name = true ∧
  ca.supports Kind.gregory.name = true ∧ ca.supports Kind.chinese.name = true

theorem conflicts {nu ca : Catalog} (b : Base) (given : Full nu ca) :
    SystemChoice.supports nu b = [ascii "latn",ascii "arab"] ∧
    supports ca b = [ascii "gregory",ascii "chinese"] ∧
    lastOther (SystemChoice.names nu) (ascii "arab") = some (ascii "latn") ∧
    lastOther (SystemChoice.names nu) (ascii "latn") = some (ascii "arab") ∧
    lastOther (names ca) (ascii "gregory") = some (ascii "chinese") ∧
    lastOther (names ca) (ascii "chinese") = some (ascii "gregory") := by
  obtain ⟨x,y,a,z⟩ := given
  obtain ⟨xx,yy⟩ := SystemChoice.both x y
  obtain ⟨aa,zz⟩ := both a z
  refine ⟨?_,?_,xx,yy,zz,aa⟩
  · rw [(SystemChoice.matrix b nu).included]
    unfold SystemChoice.names SystemChoice.available SystemChoice.choices
    rw [List.filter_cons,List.filter_cons,x,y]
    rfl
  · rw [(matrix b ca).included]
    unfold names available order
    rw [List.filter_cons,List.filter_cons,a,z]
    rfl

end JsProof.Objects.Intl.DateSystems
