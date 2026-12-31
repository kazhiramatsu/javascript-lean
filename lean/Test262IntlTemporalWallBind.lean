import ObjectIntlTemporalWallOrder
import Test262IntlTemporalEraValues

/-!
Both string inputs are converted into six distinct Temporal payloads.
Allocation preserves the previous slots. For the range method enter the
continuation with the two original identities in order, including the
descending PlainTime interval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWall
open Values (Text Number)
open Objects


open Intl.TemporalWall
open Temporal (World)
open IntlTemporalEra (Slot Enter Proto)

inductive Build (p : Proto) : World Unit → List (Shape × City) → World Unit → Prop
  | done : Build p w [] w
  | step {s : Shape} {c : City} :
    Temporal.ISO.Parsed s.family c.source ⟨value s c,.utc⟩ →
    w.Created p (value s c) i t → Build p t rest u → Build p w ((s,c)::rest) u

def Live (w : World Unit) (s : Shape) (c : City) (i : ObjectId) :=
  w.internal i = some (value s c) ∧ Slot (.plain s.form) w i

def Bound (w : World Unit) (x : Shape × City) := ∃ i, Live w x.1 x.2 i

theorem construct (p : Proto) (w : World Unit) (ks) :
    ∃ u, Build p w ks u ∧ w.extendsHeap u ∧ ∀ x ∈ ks, Bound u x := by
  induction ks generalizing w with
  | nil => exact ⟨w,.done,World.unchanged w,fun _ m => False.elim (by cases m)⟩
  | cons k ks ih =>
    rcases k with ⟨s,c⟩
    obtain ⟨i,t,_,made⟩ := World.created w p (valid s c).1
    obtain ⟨u,later,ext,ready⟩ := ih t
    have step := made.2.2.2.2.2.2
    refine ⟨u,.step (parsed ..) made later,⟨ext.1.trans step.1,?_⟩,?_⟩
    · intro j o hit
      have a := step.2 j o hit
      have b := ext.2 j o a.1
      exact ⟨b.1,b.2.trans a.2⟩
    · intro x hit
      cases hit with
      | head =>
        have alive := (ext.2 _ _ made.2.2.1).2.trans made.2.2.2.1
        exact ⟨i,alive,_,alive,(valid s c).2⟩
      | tail _ h => exact ready _ h

def Invocation (w : World Unit) (s : Site) (pair : Bool) : Prop :=
  (∃ i, Live w s.kind s.city i ∧ ∀ ops, Intl.DateKind.Converted w.slots ops w.heap
     (.object i) (.object i) w.heap) ∧
  (pair = true → ∃ i j, Live w s.kind .apia i ∧ Live w s.kind .la j ∧ i ≠ j ∧ Enter w i j)

theorem distinct (s : Shape) : value s .apia ≠ value s .la := by
  cases s <;> intro err <;> cases err

theorem invocation {w} (ready : ∀ x ∈ inputs, Bound w x) (s : Site) (pair : Bool) :
    Invocation w s pair := by
  have all := (gap s pair).2
  obtain ⟨i,hit⟩ := ready _ (all s.city)
  refine ⟨⟨i,hit,IntlTemporalEra.preserved hit.2⟩,?_⟩
  intro _
  obtain ⟨a,left⟩ := ready _ (all .apia)
  obtain ⟨b,right⟩ := ready _ (all .la)
  refine ⟨a,b,left,right,?_,IntlTemporalEra.enter left.2 right.2⟩
  rintro rfl
  exact distinct _ (Option.some.inj (left.1.symm.trans right.1))

end JsProof.Test262.IntlTemporalWall
