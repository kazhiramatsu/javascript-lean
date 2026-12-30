import Test262TemporalMonthGridCheck

/-!
Prepare constructor or from results before the outer loop. A pair retains its receiver by identity. A numeric record retains only its primitive fields until the iteration begins.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

structure Cell where
  row : Row
  original : Payload
  actual : Payload
  receiver : ObjectId
  entry : ObjectId

def Cell.ref (c : Cell) : V := .object c.entry

def Saved (r : Realm) (w : World S) (a : Row) (v : Payload) (i : ObjectId) :=
  a.early = true → ∃ u, World.Created u r.proto v i w

theorem savedLater (saved : Saved r w a v i) (ext : w.extendsHeap t) : Saved r t a v i := by
  intro early
  obtain ⟨u,valid,fresh,node,content,slot,other,grow⟩ := saved early
  obtain ⟨live,matchSlot⟩ := ext.2 _ _ node
  refine ⟨u,valid,fresh,live,matchSlot.trans content,?_,?_,World.append grow ext⟩
  · rw [World.slots,matchSlot]
    exact slot
  · intro f diff
    rw [World.slots,matchSlot]
    exact other f diff

def Early (strict : Bool) (r : Realm) (w : World S) (a : Row) (v : Payload)
    (i : ObjectId) (t : World S) : Prop :=
  if a.early then
    TemporalAccessor.Lookup strict r w a.source ∧ Converted a.source v ∧
      w.create r.proto v = some (i,t) ∧ World.Created w r.proto v i t
  else t = w

theorem prepare (strict : Bool) (live : Live r s w) (ok : Valid s a v y) :
    ∃ i t, Early strict r w a v i t ∧ Saved r t a v i ∧ w.extendsHeap t := by
  cases early : a.early with
  | false =>
    refine ⟨0,w,?_,fun yes => ?_,World.unchanged _⟩
    · rw [Early,early]; rfl
    · rw [early] at yes; cases yes
  | true =>
    obtain ⟨i,t,make,done⟩ := World.created w r.proto ok.converted.spec.2
    refine ⟨i,t,?_,fun _ => ⟨w,done⟩,done.2.2.2.2.2.2⟩
    rw [Early,early]
    exact ⟨live.lookup _ _ (ok.direct early).2,ok.converted,make,done⟩

/-- Only the array prototype address is consumed by TemporalTypes.literal. -/
def arrayRealm (d : ObjectId) : TemporalInvalid.Realm :=
  {TemporalInvalid.Example.realm with arrayProto := d}

def Entry (d : ObjectId) (w : World S) (a : Row) (i j : ObjectId) (t : World S) :=
  if a.nested then TemporalTypes.Literal (arrayRealm d) w (a.data i) j t
  else i = j ∧ t = w

def Access (w : World S) (a : Row) (i j : ObjectId) :=
  if a.nested then Available w j (a.data i).length 0 (a.data i)
  else i = j

theorem entry (d i : ObjectId) (w : World S) (ok : Valid s a v y) :
    ∃ j t, Entry d w a i j t ∧ Access t a i j ∧ w.extendsHeap t := by
  unfold Entry Access
  cases a.nested with
  | false => exact ⟨i,w,⟨rfl,rfl⟩,rfl,World.unchanged _⟩
  | true => exact TemporalTypes.literal (arrayRealm d) w (ok.size i)

structure Ready (r : Realm) (s : Site) (w : World S) (c : Cell) : Prop where
  valid : Valid s c.row c.original c.actual
  saved : Saved r w c.row c.original c.receiver
  access : Access w c.row c.receiver c.entry

theorem Ready.keep {c : Cell} (ready : Ready r s w c) (ext : w.extendsHeap t) :
    Ready r s t c := by
  refine ⟨ready.valid,savedLater ready.saved ext,?_⟩
  have data := ready.access
  unfold Access at data ⊢
  generalize c.row.nested = b at data ⊢
  cases b
  · exact data
  · exact Available.later data ext

end JsProof.Test262.TemporalMonthGrid
