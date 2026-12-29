import Test262TemporalPairRealm

/-!
On a branded date a missing non-ISO calendar annotation denotes the
ISO calendar. Replacing an annotation is permitted only on a fresh
node. Preserve all earlier annotations, including ISO, through growth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


def mark (a : Calendars) (i : ObjectId) (tag : Option Civil.System) : Calendars :=
  fun j => if j = i then tag else a j

structure Growth (w : World S) (a : Calendars) (t : World S) (b : Calendars) : Prop where
  kept : w.extendsHeap t
  prior : ∀ {i o}, w.heap.node i = some o → b i = a i

structure Marked (r : Host) (c : Context) (v : DateValue) (tag : Option Civil.System)
    (w : World S) (a : Calendars) (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some (r.prototype c.p.kind.family)}
  slot : w.internal i = some (v.payload c.p.kind)
  brand : w.slots i c.p.kind.family
  calendar : a i = tag

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}
variable {tag : Option Civil.System}

theorem Growth.trans (x : Growth w a t b) (y : Growth t b u l) : Growth w a u l :=
  ⟨World.append x.kept y.kept,fun h => (y.prior (x.kept.2 _ _ h).1).trans (x.prior h)⟩

theorem Growth.extension (x : Growth w a t b) : Extension w a t b := by
  refine ⟨x.kept,?_⟩
  intro h q d n before
  have k := before.keep x.kept
  exact ⟨k.node,k.slot,k.brand,(x.prior before.node).trans before.calendar⟩

theorem Growth.same (kept : w.extendsHeap t) (a : Calendars) : Growth w a t a :=
  ⟨kept,fun _ => rfl⟩

theorem fresh (ex : w.extendsHeap t) (h : w.heap.node i = none) (a : Calendars)
    (tag : Option Civil.System) : Growth w a t (mark a i tag) := by
  refine ⟨ex,?_⟩
  intro j o occupied
  have ne : j ≠ i := by intro eq;rw [eq,h] at occupied;contradiction
  exact ite_eq_right ne

theorem civil (h : At r.host c.p v w a i) : Marked r c v (some c.p.system) w a i :=
  ⟨h.node,h.slot,h.brand,h.calendar⟩

theorem Marked.keep (h : Marked r c v tag w a i) (ex : Growth w a t b) : Marked r c v tag t b i := by
  obtain ⟨node,slot⟩ := ex.kept.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_,(ex.prior h.node).trans h.calendar⟩
  rw [World.slots,slot]
  exact h.brand

structure FreshCopy (r : Host) (c : Context) (v : DateValue) (tag : Option Civil.System)
    (w : World S) (a : Calendars) (j : ObjectId) (t : World S) (b : Calendars) : Prop where
  create : w.create r.prototype (v.payload c.p.kind) = some (j,t)
  allocated : World.Created w r.prototype (v.payload c.p.kind) j t
  tagged : b = mark a j tag
  held : Marked r c v tag t b j

theorem allocate (r : Host) (w : World S) (a : Calendars) (tag : Option Civil.System)
    (ok : Shift.Valid c.p.system c.p.kind v) :
    ∃ j t b, FreshCopy r c v tag w a j t b ∧ Growth w a t b := by
  obtain ⟨j,t,made,new⟩ := World.created w r.prototype ok.projection.valid
  refine ⟨j,t,mark a j tag,⟨made,new,rfl,?_⟩,fresh new.2.2.2.2.2.2 new.2.1 a tag⟩
  obtain ⟨_,_,node,internal,brand,_⟩ := new
  rw [ok.projection.family] at node brand
  exact ⟨node,internal,brand,ite_eq_left rfl⟩

end JsProof.Test262.TemporalPair
