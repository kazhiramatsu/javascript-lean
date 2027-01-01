import FlowTemporalZoneBagHistory

/-!
Rebuild a list using its actual elements, in order. For for-of the
iterator re-reads length even at exhaustion. The old Array literal
witness gives the new realm its size bound. A standalone list never
constructs an Array and needs no such bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)
open TemporalInfinity (Series Sequence)
open TemporalZoneComposition (Loop)
variable {v : Option Point}
variable {w₀ u₀ t₀ : World T} {r₀ : Realm} {i₀ j₀ : ObjectId} {mode : Bool}


open TemporalInfinity (Along)
open TemporalOffset (Available Walk)
open Assign (indexKey lengthKey)

theorem next_available {xs : List Text} {i limit pos : Nat}
    (ready : Available w i limit pos (x :: xs)) (ext : w.extendsHeap u) :
    Available u i limit (pos + 1) xs := by
  refine ⟨?_,?_⟩
  · rw [Nat.add_right_comm]; exact ready.1
  · intro v kept
    obtain ⟨size,data⟩ := ready.2 v (World.append ext kept)
    cases data with
    | cons _ _ rest => exact ⟨size,rest⟩

theorem replay_walk {f : TemporalOffset.Step S} {i limit pos : Nat} {xs : List Text}
    (each : Along f xs w) (ready : Available w i limit pos xs) :
    ∃ t, Walk f i limit w pos xs t ∧ w.extendsHeap t := by
  induction xs generalizing pos w with
  | nil =>
    have last : pos = limit := ready.1
    rw [last]
    exact ⟨w,.done (ready.2 w (World.unchanged _)).1,World.unchanged _⟩
  | cons x xs ih =>
    obtain ⟨u,one,wu⟩ := each _ (.head _) _ (World.unchanged _)
    obtain ⟨t,tail,ut⟩ := ih (each.tail.later wu) (next_available ready wu)
    have len : pos + (xs.length + 1) = limit := ready.1
    have lt : pos < limit := by
      rw [← len,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨size,data⟩ := ready.2 _ (World.unchanged _)
    cases data with
    | cons hit shape _ =>
      cases shape
      exact ⟨t,.more size lt hit one tail,World.append wu ut⟩

theorem replay_loop {f : TemporalOffset.Step S} {form : Form} {xs : List Text}
    (each : Along f xs w)
    (size : form ≠ .standalone → xs.length ≤ Arrays.maxLength) :
    ∃ t, Loop r f xs form w t ∧ w.extendsHeap t := by
  cases form with
  | standalone => exact TemporalInfinity.sequenceAt each 0
  | each => exact TemporalInfinity.loop r true text each (size (fun bad => nomatch bad))
  | forOf =>
    obtain ⟨a,u,lit,ready,wu⟩ := TemporalOffset.literal r w (size (fun bad => nomatch bad))
    obtain ⟨t,walk,ut⟩ := replay_walk (each.later wu) ready
    exact ⟨t,⟨a,u,lit,walk⟩,World.append wu ut⟩

theorem replay_along {f : TemporalInfinity.Step T A} {g : TemporalInfinity.Step S A} {xs : List A}
    (history : History f xs w₀ t₀)
    (rebuild : ∀ {a u₀ t₀ u}, w₀.extendsHeap u₀ → f a u₀ t₀ → w.extendsHeap u →
      ∃ t, g a u t ∧ u.extendsHeap t) : Along g xs w := by
  intro a mem u wu
  obtain ⟨prior,after,kept,old⟩ := history.2 a mem
  exact rebuild kept old wu

end JsProof.Test262.TemporalZoneBagComposition
