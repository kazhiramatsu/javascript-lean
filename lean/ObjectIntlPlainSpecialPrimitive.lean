import ObjectStringConversion

/-!
The ordinary valueOf method is looked up on the original receiver,
called with no arguments and leaves a separate counter in the heap.
The three coercions are unary plus, direct format, then diagnostic
message concatenation with the default hint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.PlainSpecial
open Values (Text)
open Conversion

def inert : Calls Nat := fun _ _ _ h => (.typeError,h)
def ownMethod := ({prototype:=some 0} : Object).put valueOfKey (.fresh (.object 2))
def start (counter : Nat) : Heap Nat :=
  ⟨[{},ownMethod,{prototype:=some 0}],counter⟩

def body (result : Text) : Operations Nat where
  get h i key := get inert h i key (.object i) 2
  callable _ f := decide (f = .object 2)
  call h f self args := if f = .object 2 ∧ self = .object 1 ∧ args = [] then
    some (.normal (.primitive (.text result)),{h with extra:=h.extra+1}) else none

theorem fallback (result : Text) (k : Nat) :
    (body result).get (start k) 1 (.symbol 0) = some (.normal .undef,start k) ∧
    (body result).get (start k) 1 valueOfKey = some (.normal (.object 2),start k) ∧
    ∀ f self args out, (body result).call (start k) f self args = some out →
      f = .object 2 ∧ self = .object 1 ∧ args = [] ∧
      out = (.normal (.primitive (.text result)),start (k+1)) := by
  refine ⟨rfl,rfl,?_⟩
  intro f self args out ok
  unfold body at ok
  dsimp only at ok
  split at ok
  next yes => cases ok;exact ⟨yes.1,yes.2.1,yes.2.2,rfl⟩
  next => cases ok

theorem reduced (result : Text) (k : Nat) (hint : Option Hint)
    (standard : hint = some .number ∨ hint = none) :
    Exotic.Converts (body result) 0 (start k) hint (.object 1)
      (.normal (.primitive (.text result)),start (k+1)) := by
  rcases standard with rfl | rfl <;> exact Exotic.run_iff.mp rfl

structure Converts (result : Text) (k : Nat) : Prop where
  lookup : (body result).get (start k) 1 valueOfKey =
    some (.normal (.object 2),start k)
  plus : Exotic.Converts (body result) 0 (start k) (some .number) (.object 1)
    (.normal (.primitive (.text result)),start (k+1))
  direct : Exotic.Converts (body result) 0 (start (k+1)) (some .number) (.object 1)
    (.normal (.primitive (.text result)),start (k+2))
  diagnostic : Exotic.Converts (body result) 0 (start (k+2)) none (.object 1)
    (.normal (.primitive (.text result)),start (k+3))

theorem three (result : Text) (k : Nat) : Converts result k :=
  ⟨(fallback result k).2.1,reduced _ _ _ (.inl rfl),reduced _ _ _ (.inl rfl),
    reduced _ _ _ (.inr rfl)⟩

end JsProof.Objects.Intl.PlainSpecial
