import ObjectIntlSubclassEntry
import ObjectIntlRelativeParts
import ObjectIntlListParts
import ObjectIntlEmptyOptionsSpread

/-!
Locale returns its canonical tag. ListFormat and RelativeTimeFormat
use arbitrary stable part-selection data for the same initialized slots.
Neither intrinsic can see the marker through the receiver brand slot.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Values (Text)
open Options (field ascii)
open Options.Record (string)

structure LanguageData where
  list : ListParts.Select
  relative : Relative.Data

def day : Relative.Arguments := ⟨.ofNat 7,ascii "day"⟩
def expected (d : LanguageData) : Kind → Value
  | .locale => de
  | .list => string (ListParts.format d.list words)
  | .relative => string (Relative.format d.relative day)
  | .segmenter => .undef

def render (d : LanguageData) (k : Kind) (h : Memory)
    (args : List Value) : Option (Outcome Unit Value) :=
  match k,args with
  | .locale,[] => some (.normal de,h)
  | .list,[.object i] => do
    guard (h.node i = some array ∧ h.node 10 = some arrayPrototype)
    return (.normal (string (ListParts.format d.list words)),h)
  | .relative,[v,u] => Outcome.after (Relative.normalize Options.Range.ops 0 h v u) fun a t =>
    some (.normal (string (Relative.format d.relative a)),t)
  | _,_ => none

def implementation (d : LanguageData) (k : Kind) (only : Bool) :
    FunctionDispatch.Invoke Unit := fun h index self args =>
  if index = 4 then
    enter (brands k only) k.service.name self args h (fun _ actual cur => render d k cur actual)
  else none

theorem rendering (d : LanguageData) (k : Kind) {only : Bool}
    (correct : Real k only) (ordinary : k ≠ .segmenter) :
    render d k (state k only) k.args = some (.normal (expected d k),state k only) := by
  cases k with
  | locale => rfl
  | list =>
    cases only with
    | true => cases correct.mp rfl
    | false => rfl
  | relative => rfl
  | segmenter => exact False.elim (ordinary rfl)

structure Rendered (d : LanguageData) (k : Kind) (only : Bool) (self : ObjectId) : Prop where
  entry : Methods k only self
  direct : ∀ realm, Invocation.invoke (invoke (implementation d k only) realm) (state k only)
      (.object self) (field k.property) k.args = some (.normal (expected d k),state k only)
  indirect : forward (implementation d k only) k (state k only) (.object self) k.args =
      some (.normal (expected d k),state k only)

theorem rendered (d : LanguageData) (k : Kind) {only : Bool} {i : ObjectId}
    (correct : Real k only) (ordinary : k ≠ .segmenter)
    (live : i = custom only ∨ (only = false ∧ i = 8)) : Rendered d k only i := by
  have entry := methods k only i live
  have called : implementation d k only (state k only) 4 (.object i) k.args =
      some (.normal (expected d k),state k only) := by
    rw [implementation,ite_eq_left rfl,accepts entry.qualified]
    exact rendering d k correct ordinary
  exact ⟨entry,fun r => (entry.direct _ r _).trans called,(entry.indirect _ _).trans called⟩

structure Formatted (k : Kind) : Prop where
  original : Constructed k false
  receiver : ∀ d, Rendered d k false 9
  reference : ∀ d, Rendered d k false 8
  slots : ∀ (f : Snapshot.Family), f.service = k.service →
    ∀ data, EmptyOptions.Prepared f (start k.property) data
  items : k = .list → Consumed (state .list false)
  relative : k = .relative → Relative.normalize Options.Range.ops 0 (state k false)
    (.primitive (.number (.ofNat 7))) (text "day") = some (.normal day,state k false)

theorem formatted {k : Kind} (notTag : k ≠ .locale) (notSegment : k ≠ .segmenter) :
    Formatted k :=
  have shape : Real k false := ⟨fun eq => (by cases eq),fun eq => False.elim (notTag eq)⟩
  ⟨constructed _ _,fun d => rendered d k shape notSegment (.inl rfl),
    fun d => rendered d k shape notSegment (.inr ⟨rfl,rfl⟩),
    fun _ _ _ => EmptyOptions.prepared _ _ _,fun _ => consumed on_heap,fun _ => rfl⟩

theorem locale (d : LanguageData) : Rendered d .locale true 8 :=
  rendered d _ ⟨fun _ => rfl,fun _ => rfl⟩ (by decide) (.inl rfl)

end JsProof.Objects.Intl.Subclass
