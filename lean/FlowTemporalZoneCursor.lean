import FlowTemporalZoneTable

/-!
The iterator tests length on every pull and once more when exhausted.
The same cursor and label map continue across a split in the input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}


open TemporalStringLoop (lengthAt pull pull_iff)
open TemporalInvalidComposition (read_step)
open TemporalOffset (Walk)
open Assign (lengthKey indexKey)
variable {bodyText : Text → Plan S} {op : Step S Text}

def Indexed (j n : Nat) (w : World S) (k : Nat) (x : Text) :=
  IntrinsicOwn.Reads w.heap j lengthKey (num n) ∧ k < n ∧
    IntrinsicOwn.Reads w.heap j (indexKey k) (text x)

theorem pulled : Reads (S:=S) (pull j n) (Indexed j n) := by
  intro w t k x
  rw [pull_iff,Indexed,and_assoc,and_assoc]
  rfl

def finish (j n k : Nat) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (lengthAt j n) (TemporalWorld.ensure (decide (k = n)))

def End (j n k : Nat) (w : World S) := IntrinsicOwn.Reads w.heap j lengthKey (num n) ∧ k = n

theorem finish_iff : Runs TemporalWorld.system (finish j n k) w () t ↔ End j n k w ∧ w = t := by
  rw [finish,lengthAt,read_step,TemporalWorld.ensure_iff,decide_eq_true_eq,End,and_assoc]

theorem walk_projection : Walk op j n w k xs t ↔
    Series op (Indexed j n) w k xs t ∧ End j n (k+xs.length) t := by
  induction xs generalizing k w with
  | nil =>
    constructor
    · intro h
      cases h with | done len => exact ⟨.done,len,rfl⟩
    · rintro ⟨h,len,eq⟩
      cases h
      change k = n at eq
      cases eq
      exact .done len
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k]
    constructor
    · intro h
      cases h with
      | more len bound seen step tail =>
        obtain ⟨steps,last⟩ := ih.mp tail
        exact ⟨.next ⟨len,bound,seen⟩ step steps,last⟩
    · rintro ⟨all,last⟩
      cases all with
      | next got step tail => exact .more got.1 got.2.1 got.2.2 step (ih.mpr ⟨tail,last⟩)

def walk (body : Text → Plan S) (j n k : Nat) (xs : List Text) : Plan S :=
  seq (series (pull j n) body k xs) (lift (finish j n (k+xs.length)))

theorem walk_end : Trace (walk bodyText j n k xs) w zs () t zt ↔
    Trace (series (pull j n) bodyText k xs) w zs () t zt ∧ End j n (k+xs.length) t := by
  rw [walk,seq_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    obtain ⟨test,rfl⟩ := lift_iff.mp last
    obtain ⟨ok,rfl⟩ := finish_iff.mp test
    exact ⟨ran,ok⟩
  · exact fun ⟨ran,ok⟩ => ⟨_,_,ran,lift_iff.mpr ⟨finish_iff.mpr ⟨ok,rfl⟩,rfl⟩⟩

theorem walk_iff (ok : ∀ x, Models (bodyText x) (op x)) :
    Models (walk bodyText j n k xs) (fun w t => Walk op j n w k xs t) := by
  constructor
  · intro w zs t zt h
    obtain ⟨ran,last⟩ := walk_end.mp h
    obtain ⟨steps,ext⟩ := (series_iff pulled ok).sound ran
    exact ⟨walk_projection.mpr ⟨steps,last⟩,ext⟩
  · intro w zs t h
    obtain ⟨steps,last⟩ := walk_projection.mp h
    obtain ⟨zt,run⟩ := (series_iff pulled ok).complete (zs:=zs) steps
    exact ⟨zt,walk_end.mpr ⟨run,last⟩⟩

end JsProof.Test262.TemporalZoneComposition
