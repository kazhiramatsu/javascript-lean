import Test262ArrayLocaleResizeProbe
import Test262ArrayLocaleResizeStock

/-!
An invalid typed view still has a successful ordinary length getter
that returns zero. Every nonempty visit uses the updated buffer. The helper
equation covers both string concatenation and the stock dense list's join.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedLocaleResize (Cell Expected Hook Command)
open Resizable (Block)
open ArrayJoin (Picks render)
open TypedLocaleResize (Locale Agrees Plan frame value advance small written plain result
  checkCells expected ExpectedResult get_at text_at joined)
open IteratorResizeCallback (emitted)

def check (p : Plan) : Option Expected → Bool
  | none => false
  | some xs => decide ((p.region.length p.initial.size).getD 0 = xs.length ∧ xs.length ≤ 8) &&
      checkCells p 0 0 xs

abbrev Action (p : Plan) (e : Element) (le : Bool) (b : Block) (locale : Locale) (args : List V) :=
  ArrayLocale.Ran (ops p e le b locale) (frame 0) (.object owner) locale.separator args

inductive Observed (p : Plan) (e : Element) (le : Bool) (b : Block)
    (locale : Locale) (args : List V) : Option Expected → Prop where
  | success : ExpectedResult locale xs → Stock.Joined locale xs →
      TypedGetter.Returned (ArrayJoinGrowth.layout (p.region.record e b)) (.live b.size)
        .length (TypedArrayBrands.number xs.length) →
      Action p e le b locale args (.normal (result locale.separator xs),frame (written 0 xs)) xs.length →
      Observed p e le b locale args (some xs)

variable {p : Plan} {e : Element} {le : Bool} {b : Block}
  {xs : Expected} {locale : Locale} {out : Option Expected}

theorem run (image : Image e le p.initial b) (ready : p.ready) (agrees : Agrees locale)
    (ok : check p out = true) (args : List V) : Observed p e le b locale args out := by
  cases out with
  | none => cases ok
  | some xs =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨length,size⟩,cells⟩ := ok
    have bound : (p.region.record e b).length.getD 0 = xs.length := by
      rw [IteratorResize.measured image,length]
    have got := ArrayJoinGrowth.getLength (p.region.record e b) b.size rfl
    rw [ArrayJoinGrowth.lengthValue,bound] at got
    have helper := expected locale cells size
    have parts : (xs.map plain).length ≤ 8 := by rw [List.length_map];exact size
    have visits := ArrayLocale.from_pieces (measured (n:=(xs.map plain).length)
        (by rw [bound,List.length_map]) parts args)
      (picks image ready agrees cells args) helper.fits
    rw [joined,List.length_map] at visits
    exact .success helper (Stock.join helper size) got visits

theorem invalid (image : Image e le p.initial b)
    (outside : p.region.length p.initial.size = none) (locale : Locale) (args : List V) :
    Action p e le b locale args (.normal [],frame 0) 0 := by
  have len : (p.region.record e b).length.getD 0 = 0 := by
    rw [IteratorResize.measured image,outside];rfl
  exact ArrayLocale.from_pieces (parts:=[]) (measured len (by decide) args) .done (Nat.zero_le _)
end JsProof.Test262.ArrayLocaleResize
