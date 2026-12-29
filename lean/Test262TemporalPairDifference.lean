import Test262TemporalPairRequest

/-!
The callee receives compatible calendar annotations. Its copy of the
argument keeps the annotation and the payload. The relative option
reads, conversion and result allocation are ordered by heap growth.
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


open TemporalDistance (method)

structure DurationAt (r : Host) (d : Duration) (w : World S) (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some r.durationProto}
  slot : w.internal i = some (.duration d)
  brand : w.slots i .duration

structure Returned (strict : Bool) (r : Host) (c : Context) (v z : DateValue)
    (tag : Option Civil.System) (i j : ObjectId) (w : World S) (a : Calendars)
    (week : Bool) (id : ObjectId) (t : World S) (b : Calendars) : Prop where
  left : Marked r c v tag w a i
  right : Marked r c z tag w a j
  lookup : ∀ fn, Get fn w.heap i (key (method c.sub)) (.object i) 2
    (.normal (.object (r.member c.sub)),w.heap)
  resolved : TemporalBuiltin.Resolved strict w.heap r.root (r.member c.sub)
    (.method c.p.kind.family.name true (method c.sub))
  callable : r.calls (r.member c.sub) = true
  request : Request r w week
  entry : let m := prepare r w week
          let args := .object j :: rest w week
          ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
            enter m.slots (.require c.p.kind.family) (.object i) args m.heap next = next i args m.heap
  calculation : ∃ n u x y,
    FreshCopy r c z tag (prepare r w week) a n u b ∧ Accepted c.p.kind w u week ∧
    u.internal i = some x ∧ u.internal n = some y ∧ b i = b n ∧
    Difference.fromPayload c.p.kind week c.sub x y = some (delta c week v z) ∧
    u.create (fun _ => r.durationProto) (.duration (delta c week v z)) = some (id,t) ∧
    World.Created u (fun _ => r.durationProto) (.duration (delta c week v z)) id t
  output : DurationAt r (delta c week v z) t id

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}
variable {tag : Option Civil.System} {d : Duration}

theorem DurationAt.keep (h : DurationAt r d w id) (ex : w.extendsHeap t) :
    DurationAt r d t id := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_⟩
  rw [World.slots,slot]
  exact h.brand

theorem returned (strict : Bool) (live : Live r c.p w) (kind : c.p.kind ≠ .yearMonth)
    (one : Marked r c v tag w a i) (two : Marked r c z tag w a j)
    (va : Shift.Valid c.p.system c.p.kind v) (vb : Shift.Valid c.p.system c.p.kind z)
    (ok : safe c v z) (week : Bool) :
    ∃ id t b, Returned strict r c v z tag i j w a week id t b ∧ Growth w a t b := by
  obtain ⟨given,wm,reads⟩ := requested live kind week
  have keep := Growth.same wm a
  obtain ⟨n,u,b,copy,mu⟩ := allocate (c := c) r (prepare r w week) a tag vb
  have wu := keep.trans mu
  have first := one.keep wu
  obtain ⟨result,t,made,new⟩ := World.created u (fun _ => r.durationProto)
    (v := .duration (delta c week v z)) (suitable ok kind week).valid
  refine ⟨result,t,b,⟨one,two,?_,live.resolved _ _,(live.operation _).2,given,
    fun next => accepted (one.keep keep).brand _ _ next,
    ⟨n,u,_,_,copy,reads _ mu.kept,first.slot,copy.held.slot,
      first.calendar.trans copy.held.calendar.symm,?_,made,new⟩,
    new.2.2.1,new.2.2.2.1,new.2.2.2.2.1⟩,
    wu.trans (Growth.same new.2.2.2.2.2.2 _)⟩
  · intro fn
    obtain ⟨o,node,own⟩ := (live.operation c.sub).1
    exact ⟨_,Search.parent one.node rfl rfl (.own node own),Objects.Read.data⟩
  · exact unchanged kind va vb rfl rfl week

end JsProof.Test262.TemporalPair
