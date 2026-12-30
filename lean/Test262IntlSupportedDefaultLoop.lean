import ObjectIntlResolvedDescriptor
import Test262IntlLanguageTagsLoop
import Test262Reflexivity
import NumberOrder

/-!
The observed length is either zero or one for every matching policy.
Thread the allocated descriptor object through the loop and its final
condition. Both comparisons use Number relational semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedDefault
open Values Objects


open ArrayCallback (indexValue)
open Assign (indexKey lengthKey)
open Intl.ResolvedRequest (Data post Shape shape result)
open Intl.Filter (Memory)
open Intl.Canonical (output)
open Intl.Locales (text)
open IntlLanguageTags (increment increases)

def Size (h : Memory) (i n : Nat) := ∀ call,
  Get call h i lengthKey (.object i) 1 (.normal (indexValue n),h)

inductive PropertyLoop (id n : Nat) : Nat → Memory → Prop where
  | stop : Size h id n → Number.lt (.ofNat j) (.ofNat n) = false →
      Data h id lengthKey (indexValue n) false false → PropertyLoop id n j h
  | step : Size h id n → Number.lt (.ofNat j) (.ofNat n) = true →
      Data h id (indexKey j) v true true → increment (.ofNat j) = some (.ofNat (j+1)) →
      PropertyLoop id n (j+1) (post h (.fresh v)) → PropertyLoop id n j h

theorem emptyLoop (h : Memory) (created : Intl.Canonical.Created 5 h []) :
    PropertyLoop h.nodes.length 0 0 (result h []) :=
  .stop created.length (Number.lt_irrefl _) (shape created).length

theorem single (h : Memory) (x : Text) (created : Intl.Canonical.Created 5 h [x]) :
    PropertyLoop h.nodes.length 1 0 (result h [x]) := by
  have item := (shape created).indices 0 (text x) (by change 0 < 1; decide) rfl
  have keep := Heap.allocate_preserves created.node (Intl.ResolvedRequest.describe (.fresh (text x)))
  have read : (output 5 [x]).own lengthKey = some (.data (indexValue 1) true false false) := rfl
  exact .step created.length (by kernel_rfl) item (increases (i:=0) (by decide))
    (.stop (fun _ => ⟨_,.own keep read,.data⟩) (Number.lt_irrefl _)
      (Intl.ResolvedRequest.data keep read))

structure PropertiesOf (h : Memory) (xs : List Text) : Prop where
  size : Size (result h xs) h.nodes.length xs.length
  bounded : Number.gt (.ofNat xs.length) (.ofNat 1) = false
  fields : Shape h xs
  loop : PropertyLoop h.nodes.length xs.length 0 (result h xs)

theorem properties {h : Memory} {xs : List Text} {x : Text}
    (created : Intl.Canonical.Created 5 h xs)
    (limit : xs = [] ∨ xs = [x]) : PropertiesOf h xs := by
  rcases limit with rfl|rfl
  · exact ⟨created.length,by kernel_rfl,shape created,emptyLoop _ created⟩
  · exact ⟨created.length,Number.lt_irrefl _,shape created,single _ _ created⟩

end JsProof.Test262.IntlSupportedDefault
