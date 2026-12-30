import ObjectIntlFormatInvoke

/-!
The direct locale method and the stored format method agree at each
step even though a different locale formatter is constructed at every
iteration. Detached calls, including map's three arguments, retain
the same capture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Format
open Values (Text)
open ArrayCallback (indexValue)

variable {d : Data} {r : Request} {w : World} {i f : Nat}

inductive CallsInOrder (d : Data) (r : Request) (i f : Nat) :
    World → List Input → List Text → World → Prop
  | done {w : World} : Cached d r i f w → CallsInOrder d r i f w [] [] w
  | step {w : World} : Both d r w i f x → CallsInOrder d r i f (after d r w x) xs rest t →
      CallsInOrder d r i f w (x::xs) (answer d r x :: rest) t

theorem every (c : Cached d r i f w) (xs : List Input) :
    ∃ t, CallsInOrder d r i f w xs (xs.map (answer d r)) t ∧ Cached d r i f t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done c,c⟩
  | cons x xs ih =>
    obtain ⟨t,calls,last⟩ := ih (c.both x).keep
    exact ⟨t,.step (c.both x) calls,last⟩

inductive Pairs (d : Data) (r : Request) (w : World) (i f : Nat) :
    List Input → List Text → Prop
  | done : Pairs d r w i f [] []
  | step {x : Input} : Access i f w w →
      callback d w f (.object i) [x.value] = some y →
      callback d w f .undef [x.value] = some y → Text.Representable y →
      Pairs d r w i f xs ys → Pairs d r w i f (x::xs) (y::ys)

theorem detached (c : Cached d r i f w) (xs : List Input) :
    Pairs d r w i f xs (xs.map (answer d r)) := by
  induction xs with
  | nil => exact .done
  | cons x _ ih =>
    exact .step c.access (c.call _ x []) (c.call _ x []) (d.safe _ _) ih

def startAt (d : Data) (r : Request) := bound d r (emptyWorld r)
def receiver (r : Request) := indexed (emptyWorld r)
def fn (d : Data) (r : Request) := idOf d r (emptyWorld r)

structure Matched (d : Data) (r : Request) (xs : List Input) : Prop where
  constructed : Opened d r (emptyWorld r)
  both : Pairs d r (startAt d r) (receiver r) (fn d r) xs (xs.map (answer d r))
  methods : ∃ t, CallsInOrder d r (receiver r) (fn d r) (startAt d r) xs
    (xs.map (answer d r)) t ∧ Cached d r (receiver r) (fn d r) t
  mapArgs : ∀ (x : Input) j a, callback d (startAt d r) (fn d r) .undef
    [x.value,indexValue j,.object a] = some (answer d r x)

theorem matched (d : Data) (r : Request) (xs : List Input) : Matched d r xs := by
  have made : Opened d r (emptyWorld r) := opened d (start r)
  exact ⟨made,detached made.active _,every made.active _,
    fun x j a => made.active.call _ x [indexValue j,.object a]⟩

end JsProof.Objects.Intl.Format
