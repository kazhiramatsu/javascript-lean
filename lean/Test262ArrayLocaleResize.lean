import Test262ArrayLocaleResizeRead
import Test262ArrayLocaleResizeFlow
import Test262ArrayLocaleResizeTurns

/-!
A host-conditional result. The method works with arbitrary host
separators up to 128 units. Only the enabled small numeric domain must
have the default decimal spellings used by the helper. The two
strictness modes select different receiver binding for the overrides.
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

def verify : Script → Bool
  | .ordinary s cs => ordinary s cs
  | .overridden a b => a.ok true && b.ok false

def Behaves (strict : Bool) (locale : Locale) (args : List V) : Script → Prop
  | .ordinary s cs => Ordinary s cs locale args
  | .overridden a b => ∀ le enabled,
      Both strict locale args a b le (ForOf.Resize.constructors enabled)

def Passed (strict : Bool) (p : Script) :=
  ∀ locale, Agrees locale → ∀ args, Behaves strict locale args p

theorem sound {p : Script} (ok : verify p = true) (strict : Bool) :
    Passed strict p := by
  intro locale agrees args
  cases p with
  | ordinary s cs => exact regular ok agrees args
  | overridden a b =>
    rw [verify,Bool.and_eq_true] at ok
    exact fun _ _ => ⟨TypedLocaleResize.restored strict agrees args ok.1 ok.2 _ _,
      all ok.1 agrees args _ _,all ok.2 agrees args _ _⟩
end JsProof.Test262.ArrayLocaleResize
