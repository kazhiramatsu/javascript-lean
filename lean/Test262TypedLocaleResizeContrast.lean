import Test262TypedLocaleResizeCheck
import Test262IteratorStableWrites

/-!
A permitted alternative digit already suffices on a one-cell view.
The trace is unique, so a locale-free ordinary digit claim would fail.
This is an independent synthetic control, not a claim that all hosts use
this digit.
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

namespace Contrast

def alternate : Locale :=
  ⟨[44],⟨(by intro n h;cases h with
    | head => decide
    | tail _ h => cases h),by decide⟩,by decide,fun _ => [1632]⟩

theorem different : ¬ Agrees alternate := by
  intro h
  have bad : [1632] = ([48] : Text) := h false 0 (by decide)
  cases bad

def sample : Plan := ⟨⟨0,some 1⟩,IteratorStable.empty 1,none⟩
def bits (e : Element) := extent e 1 DataViews.zeros

theorem one (e : Element) (le : Bool) (args : List V) :
    Action sample e le (bits e) alternate args (.normal [1632],frame 1) 1 := by
  have image : Image e le sample.initial (bits e) :=
    IteratorStable.empty_image e le (show 1 ≤ 8 by decide)
  have size : (sample.region.record e (bits e)).length = some ([[1632]] : List Text).length := by
    rw [IteratorResize.measured image]
    rfl
  have row : Picks ((ops sample e le (bits e) alternate).adapt args)
      owner (frame 0) 0 [[1632]] (frame 1) := by
    refine .more (v:=value (format e).big (some 0)) (t:=frame 0) (u:=frame 1)
      (get_at (p:=sample) (seen:=0) (locale:=alternate) image (Nat.zero_le _) (by decide) rfl)
      ?_ .done
    cases e <;> rfl
  exact from_pieces (sep:=[44]) size row (by decide)

theorem no_ascii (e : Element) (le : Bool) (args : List V) :
    ¬ Observed sample e le (bits e) alternate args (some [some 0]) := by
  intro claim
  cases claim with
  | success _ text =>
    have eq := (one e le args).unique text
    change (Objects.Completion.normal [1632],frame 1) =
      (Objects.Completion.normal [48],frame 1) at eq
    cases eq

end Contrast
end JsProof.Test262.TypedLocaleResize
