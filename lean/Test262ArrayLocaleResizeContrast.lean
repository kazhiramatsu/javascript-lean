import Test262ArrayLocaleResizeCheck
import Test262TypedLocaleResizeContrast

/-!
A one-element ordinary invocation distinguishes Arabic-Indic zero
from the helper's ASCII digit even though all indexed operations succeed.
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

namespace Contrast
open TypedLocaleResize.Contrast (alternate sample bits)

theorem one (e : Element) (le : Bool) (args : List V) :
    Action sample e le (bits e) alternate args (.normal [1632],frame 1) 1 := by
  have image : Image e le sample.initial (bits e) :=
    IteratorStable.empty_image e le (show 1 ≤ 8 by decide)
  have size : (sample.region.record e (bits e)).length.getD 0 = 1 := by
    rw [IteratorResize.measured image];rfl
  have row : Picks ((ops sample e le (bits e) alternate).adapt args)
      owner (frame 0) 0 [[1632]] (frame 1) := by
    refine .more (v:=value (format e).big (some 0)) (t:=frame 0) (u:=frame 1)
      (fetch (p:=sample) (seen:=0) (locale:=alternate) image (Nat.zero_le _) (by decide) rfl)
      ?_ .done
    cases e <;> rfl
  exact ArrayLocale.from_pieces (sep:=[44]) (measured size (by decide) args) row (by decide)

theorem no_ascii (e : Element) (le : Bool) (args : List V) :
    ¬ Observed sample e le (bits e) alternate args (some [some 0]) := by
  intro claim
  cases claim with
  | success _ _ _ text =>
    have eq := (one e le args).unique text
    change (Objects.Completion.normal [1632],frame 1) =
      (Objects.Completion.normal [48],frame 1) at eq
    cases eq

end Contrast
end JsProof.Test262.ArrayLocaleResize
