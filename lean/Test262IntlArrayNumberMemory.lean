import ObjectIntlArrayNumberCall
import Test262TypedLocaleRealm

/-!
For every callback supplied by the numeric helper, the original uses a direct constructor argument. Cover both byte orders and all supported numeric elements, including Float16. The second callback argument is deliberately unused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayNumber
open Values Objects


open Intl.ArrayNumber
open TypedArrays (Element)
open TypedArrayFamily (Factory)
open TypedArrayIndex (Sample Snapshot Prepared)
open TypedRange (Lookup Indexed)
open TypedLocale (lookup standard)
open DataViews (Bytes)
def sample : Sample := ⟨.numeric,false,false,false,[.number (.ofNat 0)]⟩
def factory : Factory := .passthrough
def record (k : Element) := sample.record k factory
def memory (k : Element) (le : Bool) (mem : Bytes) := sample.snapshot k factory le mem

set_option exponentiation.threshold 4096
theorem checked : sample.check = true := by rfl

def Seen (s : Snapshot) (h : Store) (sep reply : Text) :=
  TypedArrays.Locale.Ran (steps (TypedJoin.base s) reply) s.record h sep args
    (.normal reply,boxed h) 1

theorem observed {k le mem} (prepared : Prepared sample k factory le mem)
    {h : Store} (frame : Frame h) (sep : Text) {reply : Text} (fits : Text.Representable reply) :
    Seen (memory k le mem) h sep reply := by
  let a := memory k le mem
  have slots : Indexed a.record a.little a.bytes sample.cells :=
    TypedRange.indexed prepared.length (by decide) (fun i _ hit => prepared.liveValue rfl i hit)
  have get := TypedJoin.readFrom (a:=a) slots 0 (.number (.ofNat 0)) rfl Unit h
  have picks : ArrayJoin.Picks ((steps (TypedJoin.base a) reply).adapt args) a.record.id h
      0 [reply] (boxed h) :=
    .more (t:=h) (u:=boxed h) get (single frame _ reply) .done
  exact TypedArrays.Locale.from_pieces (sep:=sep) prepared.length picks fits.2
end JsProof.Test262.IntlArrayNumber
