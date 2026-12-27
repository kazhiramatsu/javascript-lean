import Test262TemporalWallRead

/-!
A phase creates one or more argument arrays, then reads the same
arrays once per offset. Availability persists through every allocation,
including the RangeError objects produced by the other mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalWall
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open TemporalOffset (Step Available ArrayLiteral Walk)
open TemporalLimits (Body Group)

variable {S : Type} {r : Realm} {w t : World S} {bs : List Block} {ids : List ObjectId}
  {m : Text} {strict : Bool} {p : Phase} {ps : Program}

inductive Built (r : Realm) : World S → List Block → List ObjectId → World S → Prop where
  | done {u} : Built r u [] [] u
  | more {u v z b rest j js} : ArrayLiteral r u b.strings j v →
      Built r v rest js z → Built r u (b::rest) (j::js) z

inductive Usable (w : World S) : List Block → List ObjectId → Prop where
  | done : Usable w [] []
  | more {j js rest} {b : Block} : Available w j b.strings.length 0 b.strings →
      Usable w rest js → Usable w (b::rest) (j::js)

theorem Usable.preserved (h : Usable w bs ids) (later : w.extendsHeap t) :
    Usable t bs ids := by
  induction h with
  | done => exact .done
  | more items _ ih => exact .more (TemporalLimits.again items later) ih

def fits (b : Block) : Bool := decide (b.strings.length ≤ Arrays.maxLength)

theorem build (r : Realm) (w : World S) (bounded : bs.all fits = true) :
    ∃ ids v, Built r w bs ids v ∧ Usable v bs ids ∧ w.extendsHeap v := by
  induction bs generalizing w with
  | nil => exact ⟨_,_,.done,.done,World.unchanged _⟩
  | cons b rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at bounded
    obtain ⟨j,u,built,readable,wu⟩ := TemporalOffset.literal r w
      (xs := b.strings) (of_decide_eq_true bounded.1)
    obtain ⟨js,t,made,avail,ut⟩ := ih u bounded.2
    exact ⟨_,_,.more built made,.more (TemporalLimits.again readable ut) avail,World.append wu ut⟩

inductive Each (strict : Bool) (r : Realm) (m : Text) :
    World S → List Block → List ObjectId → World S → Prop where
  | done {u} : Each strict r m u [] [] u
  | more {u v z j js rest} {b : Block} :
      Walk (Body strict r site none 0 b.succeeds [.offset m]) j b.strings.length u 0 b.strings v →
      Each strict r m v rest js z → Each strict r m u (b::rest) (j::js) z

theorem each (strict : Bool) (pre : Live r site w) (h : Usable w bs ids)
    (ok : sections bs m = true) : ∃ t, Each strict r m w bs ids t ∧ w.extendsHeap t := by
  unfold sections at ok
  induction bs generalizing w ids with
  | nil =>
    cases h
    exact ⟨_,.done,World.unchanged _⟩
  | cons b rest ih =>
    cases h with
    | more items ready =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      have stored : TemporalText.Bound r w site none 0 :=
        ⟨rfl,(fun x => by cases x),fun _ x => by cases x⟩
      obtain ⟨u,seen,wu⟩ := TemporalLimits.loop strict pre stored items (TemporalLimits.grouped ok.1)
      obtain ⟨t,other,ut⟩ := ih (pre.preserved wu) (ready.preserved wu) ok.2
      exact ⟨_,.more seen other,World.append wu ut⟩

end JsProof.Test262.TemporalWall
