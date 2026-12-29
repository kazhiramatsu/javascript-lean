import Test262TypedLocaleResizeTurns
import Test262IteratorFragments

/-!
Conditional result only. Unlike an equality between two locale calls on
identical inputs, these assertions compare locale output with ordinary
addition of decimal literals. The host spelling condition is explicit.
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

def verify : Script → Bool
  | .ordinary s cs => ordinary s cs
  | .overridden a b => a.ok true && b.ok false

def Behaves (strict : Bool) (locale : Locale) (args : List V) : Script → Prop
  | .ordinary s cs => Ordinary s cs locale args
  | .overridden a b => ∀ le enabled,
      Restored strict locale args a b le (ForOf.Resize.constructors enabled)

structure Passed (strict : Bool) (p : Script) : Prop where
  lookup : ∀ l cap, TypedRange.Lookup "toLocaleString" TypedLocale.standard l cap
  iteration : ∀ locale, Agrees locale → ∀ args, Behaves strict locale args p

theorem sound {p : Script} (ok : verify p = true) (strict : Bool) :
    Passed strict p := by
  refine ⟨TypedLocale.lookup,?_⟩
  intro locale agrees args
  cases p with
  | ordinary s cs => exact regular ok agrees args
  | overridden a b =>
    rw [verify,Bool.and_eq_true] at ok
    exact fun _ _ => restored strict agrees args ok.1 ok.2 _ _
end JsProof.Test262.TypedLocaleResize
