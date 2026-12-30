import ObjectIntlCatalogKeyRealm
import ObjectIntlCanonicalResult

/-!
First the literal key, then a freshly boxed string, then a
method returning the same string. The array produced by each
successful call is fresh, and later calls preserve earlier results.
ToString on the last Symbol fails before dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Keys
open Values (Text)
open Canonical (normal output Created created)
open Strings.Creation (Executed executed)

def first (xs : List Text) := (normal 4 root xs).2
def second (xs : List Text) := ((first xs).allocate wrapped).2
def third (xs : List Text) := (normal 4 (second xs) xs).2
def last (xs : List Text) := (normal 4 (third xs) xs).2

structure Traced (xs : List Text) : Prop where
  literal : asText root stringKey (.normal calendar,root)
  dispatch : parseKind calendar = some .calendars
  direct : Created 4 root xs
  boxed : Executed realm (first xs) true (.supplied stringKey none)
    (.normal (.object 15),second xs)
  unbox : asText (second xs) (.object 15) (.normal calendar,second xs)
  wrapper : Created 4 (second xs) xs
  method : asText (third xs) (.object 11) (.normal calendar,third xs)
  custom : Created 4 (third xs) xs
  symbol : asText (last xs) (.symbol 2) (.typeError,last xs)
  retained : (last xs).node 14 = some (output 4 xs) ∧
    (last xs).node 16 = some (output 4 xs) ∧ (last xs).node 17 = some (output 4 xs)

theorem traced (xs : List Text) (small : xs.length ≤ Arrays.maxLength) :
    Traced xs := by
  refine ⟨Strings.coerce_iff.mp rfl, rfl, created _ _ small, executed rfl,
    Strings.coerce_iff.mp rfl, created _ _ small, Strings.coerce_iff.mp rfl,
    created _ _ small, Strings.coerce_iff.mp rfl, rfl, rfl, rfl⟩

end JsProof.Objects.Intl.Catalogue.Keys
