import Test262AnnexDateRealm
import ObjectDateLegacyYear
import Test262DateNumeric
import Test262DateFieldsCalendar

/-! A shared UTC-host projection for ordinary Date instances. A
single numeric argument denotes milliseconds. With at least two,
the Date constructor assembles local calendar fields. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateFields (Term)
open DateRealm (Holds Created)
open Objects.Assign (bind_some_iff)

def clipField : Epoch → Epoch
  | .invalid => .invalid
  | .finite n => Epoch.clip n

def build : List Term → Option Epoch
  | [] => none
  | [x] => (DateFields.field x).map clipField
  | a::b::xs => if xs.length ≤ 5 then DateFields.evaluate (a::b::xs) else none

inductive Built : List Term → Epoch → Prop where
  | single : DateFields.FieldOf x y → Built [x] (clipField y)
  | calendar : xs.length ≤ 5 → DateFields.Evaluated (a::b::xs) e → Built (a::b::xs) e

theorem built {xs e} (ok : build xs = some e) : Built xs e ∧ e.Valid := by
  match xs with
  | [] => cases ok
  | [x] =>
    cases h : DateFields.field x with
    | none => rw [build,h] at ok; cases ok
    | some y =>
      rw [build,h] at ok
      cases ok
      refine ⟨.single (DateFields.projected h),?_⟩
      cases y with
      | invalid => trivial
      | finite n => exact Epoch.clipped n
  | a::b::rest =>
    rw [build] at ok
    split at ok
    next h => exact ⟨.calendar h (DateFields.evaluated ok),(DateFields.evaluated ok).valid⟩
    next => cases ok

variable {S : Type} {w t : World S} {i : ObjectId} {e x out : Epoch}

theorem start (pre : Ready w) {xs} (ok : build xs = some e) :
    ∃ i t, Built xs e ∧ Created table.realm w e i t ∧ Ready t := by
  obtain ⟨h,v⟩ := built ok
  obtain ⟨j,t,c⟩ := DateRealm.create pre.base.base v
  exact ⟨j,t,h,c,pre.preserved c.extendsOld⟩

theorem keep (obj : Holds table.realm w i e) (ext : w.extendsHeap t) :
    Holds table.realm t i e :=
  ⟨(ext.2 i _ obj.node).1,(ext.2 i _ obj.node).2.trans obj.slot,obj.valid⟩

def ValueRead (w : World S) (i : ObjectId) (e : Epoch) : Prop :=
  Invoked .value w i ∧ enter w (.object i) [] (getter .getTime) = some (.normal e,w)

theorem value_read (pre : Ready w) (obj : Holds table.realm w i e) : ValueRead w i e :=
  ⟨pre.invoked obj .value,(DateTable.time pre.base obj).body⟩

structure YearRead (w : World S) (i : ObjectId) (e out : Epoch) : Prop where
  path : Invoked .readYear w i
  body : enter w (.object i) [] LegacyYear.getter = some (.normal out,w)
  calendar : ∃ y, ReadUTC (.get false .fullYear) e y ∧ y.safe = true ∧
    (LegacyYear.offset y).safe = true ∧ out = LegacyYear.offset y

theorem year_read (pre : Ready w) (obj : Holds table.realm w i e)
    (ok : LegacyYear.getYear e = some out) : YearRead w i e out :=
  ⟨pre.invoked obj .readYear,LegacyYear.same_heap obj.slot ok,LegacyYear.read ok⟩

structure YearWrite (f : Coerce S) (args : List V) (w : World S) (i : ObjectId)
    (e y out : Epoch) (t : World S) : Prop where
  path : Invoked .writeYear w i
  calendar : LegacyYear.Calendar e y out
  action : LegacyYear.Action f w (.object i) args (.normal out) t
  inherited : Update (.set false .fullYear) (LegacyYear.remap f) w i
    [LegacyYear.first args] (.normal out) t

theorem year_write (pre : Ready w) (obj : Holds table.realm w i e)
    {f : Coerce S} {args y} (converted : f (LegacyYear.first args) w = some (.normal y,t))
    (ready' : Ready t) (same : t.heap.node i = some (DateRealm.plain table.realm))
    (ok : LegacyYear.setYear e y = some out) :
    YearWrite f args w i e y out (t.put i out) ∧
      Ready (t.put i out) ∧ Holds table.realm (t.put i out) i out := by
  obtain ⟨calendar,valid⟩ := LegacyYear.calendar ok
  exact ⟨⟨pre.invoked obj .writeYear,calendar,(LegacyYear.commit obj.slot converted ok).1,
    LegacyYear.full_year obj.slot converted ok⟩,
    ready'.put (DateTable.Holds.distinct pre.base obj) out,⟨same,t.put_here _ _,valid⟩⟩

end JsProof.Test262.AnnexDate
