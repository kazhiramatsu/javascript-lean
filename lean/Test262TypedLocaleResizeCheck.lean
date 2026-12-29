import Test262TypedLocaleResizeProbe

/-!
A valid checked list produces a real evaluation of the typed locale
method. Invalid views fail before the first Invoke, even on hosts whose
digits differ. The normal branch requires a stable decimal spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

def check (p : Plan) (expected : Option Expected) : Bool :=
  match p.region.length p.initial.size,expected with
  | none,none => true
  | some n,some xs => decide (n = xs.length ∧ n ≤ 8) && checkCells p 0 0 xs
  | _,_ => false

abbrev Action (p : Plan) (e : Element) (le : Bool) (b : Block) (locale : Locale) (args : List V) :=
  Ran (ops p e le b locale) (p.region.record e b) (frame 0) locale.separator args

inductive Observed (p : Plan) (e : Element) (le : Bool) (b : Block)
    (locale : Locale) (args : List V) : Option Expected → Prop where
  | failed : Action p e le b locale args (.typeError,frame 0) 0 →
      Observed p e le b locale args none
  | success : ExpectedResult locale xs →
      Action p e le b locale args (.normal (result locale.separator xs),frame (written 0 xs)) xs.length →
      Observed p e le b locale args (some xs)

variable {p : Plan} {e : Element} {le : Bool} {b : Block}
  {xs : Expected} {locale : Locale} {out : Option Expected}

theorem invalid (image : Image e le p.initial b) (ok : check p none = true)
    (locale : Locale) (args : List V) : Observed p e le b locale args none := by
  refine .failed (.invalid ?_)
  rw [IteratorResize.measured image]
  unfold check at ok
  cases live : p.region.length p.initial.size with
  | none => rfl
  | some n => rw [live] at ok;cases ok

theorem run (image : Image e le p.initial b) (ready : p.ready) (agrees : Agrees locale)
    (ok : check p out = true) (args : List V) : Observed p e le b locale args out := by
  cases out with
  | none => exact invalid image ok locale args
  | some xs =>
    unfold check at ok
    cases live : p.region.length p.initial.size with
    | none => rw [live] at ok;cases ok
    | some n =>
      rw [live] at ok
      change (decide (n = xs.length ∧ n ≤ 8) && _) = true at ok
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨rfl,limit⟩,cells⟩ := ok
      have helper := expected locale cells limit
      have size : (p.region.record e b).length = some (xs.map plain).length := by
        rw [IteratorResize.measured image,List.length_map,live]
      have actual := from_pieces size (picks image ready agrees cells args) helper.fits
      rw [joined,List.length_map] at actual
      exact .success helper actual
end JsProof.Test262.TypedLocaleResize
