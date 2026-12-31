import Test262IntlTemporalEraValues
import ObjectIntlTemporalOverlapDecision

/-!
Construct all six Temporal values in one heap. Later allocation preserves
the previous slots, so repeated range arguments keep one identity even
for failing calls. Missing fields fail after brand and slot checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalOverlap
open Values (Text Number)
open Objects


open Intl.TemporalOverlap
open IntlTemporalEra (Form)
open Intl.Options (ascii)

open Temporal (World)
open TemporalConstruct (Input Literal)
open IntlTemporalEra (Slot Proto)

def input (k : Subject) : Input :=
  ⟨k.family,match k with
    | .instant => [.big total]
    | .plain .dateTime => [.integer 2024,.integer 9,.integer 19,.integer 12,
        .integer 23,.integer 37,.integer 847]
    | .plain .date => [.integer 2024,.integer 9,.integer 19]
    | .plain .yearMonth => [.integer 2024,.integer 9]
    | .plain .monthDay => [.integer 9,.integer 19]
    | .plain .time => [.integer 12,.integer 23,.integer 37,.integer 847]⟩

theorem valid (k) : (input k).Valid (value k) := by
  apply TemporalConstruct.valid
  cases k with
  | instant => rfl
  | plain s => cases s <;> kernel_rfl

inductive Creates (p : Proto) : World Unit → List Subject → World Unit → Prop
  | done : Creates p w [] w
  | step : w.Created p (value k) i t → Creates p t ks u → Creates p w (k::ks) u

def Bound (w : World Unit) (k : Subject) :=
  ∃ i, w.internal i = some (value k) ∧ Slot k w i

theorem constructed (p : Proto) (w : World Unit) (ks) :
    ∃ u, Creates p w ks u ∧ w.extendsHeap u ∧ ∀ k ∈ ks, Bound u k := by
  induction ks generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w,fun _ m => False.elim (by cases m)⟩
  | cons k ks ih =>
    obtain ⟨i,t,_,made⟩ := World.created w p (valid k).2.2.2
    obtain ⟨u,later,extends_,set⟩ := ih t
    have next := made.2.2.2.2.2.2
    refine ⟨u,.step made later,⟨extends_.1.trans next.1,?_⟩,?_⟩
    · intro j o hit
      have a := next.2 j o hit
      have b := extends_.2 j o a.1
      exact ⟨b.1,b.2.trans a.2⟩
    · intro arg present
      cases present with
      | head =>
        have live := (extends_.2 _ _ made.2.2.1).2.trans made.2.2.2.1
        exact ⟨i,live,_,live,(valid k).2.2.1⟩
      | tail _ h => exact set _ h

def execute (s : Setting) (k : Subject) (d : Data) (_ _ : Objects.Value) (h : Heap Unit) : Option (Objects.Outcome Unit Text) :=
  some (run d s k,h)

theorem reached {w k} (bound : Bound w k) (s : Setting) (d : Data) :
    ∃ i, w.internal i = some (value k) ∧
      (∀ ops, Intl.DateKind.Converted w.slots ops w.heap (.object i) (.object i) w.heap) ∧
      ∀ (brand : Intl.Slots) owner, brand owner Intl.Service.dateTime.name = true →
        ∀ ops, Intl.DateKind.run brand w.slots ops w.heap (.object owner) (.object i)
          (.object i) (execute s k d) = some (run d s k,w.heap) := by
  obtain ⟨i,cell,live⟩ := bound
  refine ⟨i,cell,IntlTemporalEra.preserved live,?_⟩
  intro brand owner ready ops
  exact IntlTemporalEra.enter live live brand owner ready ops _ _

end JsProof.Test262.IntlTemporalOverlap
