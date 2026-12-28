import Test262TemporalCalendarCall

/-!
The source loop uses either forEach with a captured length, or
for-of with an array iterator that reloads length even when exhausted.
The latter also binds a pair and preserves both entries through
the allocations needed by earlier calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {r : Realm} {w u t : World S} {x : V}
  {field : Bool} {f : Fault} {i : ObjectId} {a : Sample} {env : CalendarId.Host}
  {p : Program} {s : Site} {e : TypeErrorInfo} {v : V} {xs : List Cell} {c : Cell}
  {strict : Bool} {step : Attempt} {mode : Fault} {b : Option Fixture}
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
open TemporalInfinity (Step Along)

def Length (w : World S) (a n : Nat) :=
  Reads w.heap a lengthKey (.primitive (.number (.ofNat n)))

inductive Walk (pairs : Bool) (action : Step S Cell) (a n : Nat) :
    World S → Nat → List Cell → World S → Prop where
  | done {z} : (pairs = true → Length z a n) → Walk pairs action a n z n [] z
  | more {start mid stop pos row rest} :
      (pairs = true → Length start a n) → pos < n →
      Reads start.heap a (indexKey pos) row.element → action row start mid →
      Walk pairs action a n mid (pos+1) rest stop → Walk pairs action a n start pos (row::rest) stop

variable {idx n pos : Nat} {action : Step S Cell}

theorem walk (pairs : Bool) (h : Along action xs w)
    (avail : TemporalTypes.Available w idx n pos (xs.map Cell.element)) :
    ∃ t, Walk pairs action idx n w pos xs t ∧ w.extendsHeap t := by
  induction xs generalizing w pos with
  | nil =>
    have eq : pos = n := avail.1
    rw [eq]
    exact ⟨_,.done (fun _ => (avail.2 _ (World.unchanged _)).1),World.unchanged _⟩
  | cons x xs ih =>
    rw [List.map_cons] at avail
    have lt : pos < n := by
      have eq : pos + ((xs.map Cell.element).length + 1) = n := avail.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨len,read⟩ := avail.2 _ (World.unchanged _)
    obtain ⟨u,first,wu⟩ := h x (.head _) w (World.unchanged _)
    obtain ⟨t,rest,ut⟩ := ih (h.tail.later wu) (avail.next wu)
    exact ⟨_,.more (fun _ => len) lt (read 0 x.element rfl) first rest,World.append wu ut⟩

inductive Setup (r : Realm) (p : Program) (w : World S) :
    ObjectId → ObjectId → List Cell → World S → Prop where
  | early {i j : ObjectId} {ys : List Cell} {v z : World S} :
      p.early = true → TemporalInvalid.Setup r w p.binding i v → Built r v p.rows ys j z →
      Setup r p w i j ys z
  | late {i j : ObjectId} {ys : List Cell} {v z : World S} :
      p.early = false → Built r w p.rows ys j v → TemporalInvalid.Setup r v p.binding i z →
      Setup r p w i j ys z

theorem setup (env : CalendarId.Host) (g : Global r e p.site w) (ok : Checked p) :
    ∃ i idx xs t, Setup r p w i idx xs t ∧ Context r e p i t ∧ Available t idx xs ∧
      Valid env p.field p.fault t xs ∧ w.extendsHeap t := by
  cases early : p.early with
  | true =>
    obtain ⟨i,u,init,shared,wu⟩ := TemporalInvalid.setup r w (s := p.site) (b := p.binding) ok.setup
    obtain ⟨xs,j,t,arr,items,valid,ut⟩ := build r env u ok.small ok.rows
    have wt := World.append wu ut
    exact ⟨_,_,_,_,.early early init arr,⟨g.preserved wt,shared.preserved ut⟩,items,valid,wt⟩
  | false =>
    obtain ⟨xs,j,u,arr,items,valid,wu⟩ := build r env w ok.small ok.rows
    obtain ⟨i,t,init,shared,ut⟩ := TemporalInvalid.setup r u (s := p.site) (b := p.binding) ok.setup
    have wt := World.append wu ut
    exact ⟨_,_,_,_,.late early arr init,⟨g.preserved wt,shared⟩,
      TemporalTypes.Available.later items ut,fun c mem z e => valid c mem z (World.append ut e),wt⟩

end JsProof.Test262.TemporalCalendar
