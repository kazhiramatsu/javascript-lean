import Test262TemporalMoveState

/-!
Method operands may come from an existing immutable binding or be
constructed immediately. Lookup of the overflow property takes place
in the heap after evaluation of the corresponding argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

open TopLevel (Env Goal)
open TemporalDay (bound Pending Initialized)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {x : Start} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {k : Key} {g : Goal} {arg : V} {item : Item}
open TemporalMerge (Prepared origin prepare put)
open TemporalBoundary (NewSpan newSpan)
variable {strict flag : Bool} {op : Operand Start} {amt : Operand Amount}

inductive Arguments (strict : Bool) (r : Host) (e : Env) (w : World S) (i : ObjectId) :
    Bool → List V → Prop where
  | omitted : Arguments strict r e w i false [.object i]
  | reject {j : ObjectId} (ref : e.read (.script strict) policy = some (.object j))
      (obj : OptionAt r.base w j)
      (read : ∀ call, Get call w.heap j (key "overflow") (.object j) 1
        (.normal (str "reject"),w.heap)) :
      Arguments strict r e w i true [.object i,.object j]

theorem arguments (strict : Bool) (s : State r c st e w a) (i : ObjectId) (ok : ready st flag) :
    ∃ xs, Arguments strict r e w i flag xs := by
  cases flag with
  | false => exact ⟨_,.omitted⟩
  | true =>
    obtain ⟨j,h,b⟩ := s.policy ok
    exact ⟨_,.reject (h.read _).1 b b.read⟩

inductive Regulated (p : Params) (x : Start) : Fields → Prop where
  | unchanged : Regulated p x x.fields
  | lastDay (ordinary : x.reject = false) (k : p.kind ≠ .yearMonth)
      {y : Int} {z : Year} {m d n : Nat}
      (year : (x.fields.prepare p.system.eras p.kind).resolveYear p.system.eras = some y)
      (plan : p.system.plan y = some z)
      (month : (x.fields.prepare p.system.eras p.kind).resolveMonth z = some m)
      (width : CalendarMonth.width z.widths (m - 1) = some n)
      (day : x.fields.day = some d) (over : 0 < m ∧ 0 < n ∧ n < d) :
      Regulated p x {x.fields with day := some n}

theorem regulated {p : Params} {f : Fields} (ok : constrainDay p x = some f) :
    Regulated p x f := by
  unfold constrainDay at ok
  obtain ⟨_,ordinary,ok⟩ := Shift.unpack ok
  obtain ⟨_,k,ok⟩ := Shift.unpack ok
  obtain ⟨_,year,ok⟩ := Shift.unpack ok
  obtain ⟨_,plan,ok⟩ := Shift.unpack ok
  obtain ⟨_,month,ok⟩ := Shift.unpack ok
  obtain ⟨_,width,ok⟩ := Shift.unpack ok
  obtain ⟨_,day,ok⟩ := Shift.unpack ok
  obtain ⟨_,over,ok⟩ := Shift.unpack ok
  cases ok
  exact .lastDay (Bool.not_eq_true' _ |>.mp (Shift.requireTrue ordinary))
    (of_decide_eq_true (Shift.requireTrue k)) year plan month width day
    (of_decide_eq_true (Shift.requireTrue over))

theorem builtFromBag {p : Params} (ok : fromBag p x = some v) :
    ∃ f, Regulated p x f ∧ createDate p.system p.kind f = some v := by
  unfold fromBag at ok
  cases h : createDate p.system p.kind x.fields with
  | some u => rw [h] at ok; cases ok; exact ⟨_,.unchanged,h⟩
  | none =>
    rw [h] at ok
    obtain ⟨f,change,hit⟩ := Shift.unpack ok
    exact ⟨f,regulated change,hit⟩

structure Made (strict : Bool) (r : Host) (c : Context) (e : Env) (x : Start) (w : World S)
    (a : Calendars) (j : ObjectId) (v : DateValue) (t : World S) (b : Calendars) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap r.root r.factory c.p.factory
  calendar : (c.p.system = .iso ∧ TemporalBoundary.source c.p x.fields .calendar = none) ∨
    (c.p.system ≠ .iso ∧ e.read (.script strict) cal = some (str c.p.system.name))
  fields : ∃ i u args, Prepared r.base w (TemporalBoundary.source c.p x.fields) i u ∧
    Arguments strict r e u i x.reject args ∧
    u.create r.prototype (v.payload c.p.kind) = some (j,t) ∧
    World.Created u r.prototype (v.payload c.p.kind) j t
  resolved : ∃ f, Regulated c.p x f ∧
    (f.prepare c.p.system.eras c.p.kind).incomplete c.p.system.eras c.p.kind = false ∧
    Resolved (f.prepare c.p.system.eras c.p.kind) c.p.system c.p.kind v
  calendarSlot : b = put a j c.p.system

theorem made (strict : Bool) (s : State r c st e w a) (ok : make c st x = some v) :
    ∃ j t b, Made strict r c e x w a j v t b ∧ Shift.Valid c.p.system c.p.kind v ∧
      At r.host c.p v t b j ∧ Extension w a t b := by
  unfold make at ok
  obtain ⟨_,calOK,ok⟩ := Shift.unpack ok
  have resolved : (c.p.system = .iso ∧ TemporalBoundary.source c.p x.fields .calendar = none) ∨
      (c.p.system ≠ .iso ∧ e.read (.script strict) cal = some (str c.p.system.name)) := by
    by_cases h : c.p.system = .iso
    · exact .inl ⟨h,by rw [TemporalBoundary.source,ite_eq_left h]⟩
    have present := Shift.requireTrue calOK
    rw [calendarReady,ite_eq_right h] at present
    cases hit : seek cal st.refs with
    | none => rw [hit] at present; cases present
    | some item =>
      rw [hit] at present
      cases item with
      | calendar =>
        obtain ⟨y,boundCal,rep⟩ := s.prior hit
        change y = _ at rep
        subst y
        exact .inr ⟨h,(boundCal.read _).1⟩
      | _ => cases present
  obtain ⟨_,op,hit⟩ := Shift.unpack ok
  obtain ⟨f,reg,built⟩ := builtFromBag hit
  obtain ⟨complete,value⟩ := Civil.created built
  obtain ⟨i,u,bag⟩ := prepare s.live.fields.live.clean (TemporalBoundary.source c.p x.fields)
  obtain ⟨args,given⟩ := arguments strict (s.extend (same bag.kept a)) i (Shift.requireTrue op)
  obtain ⟨j,t,create,new⟩ := World.created u r.prototype value.projection.valid
  exact ⟨j,t,put a j c.p.system,⟨s.live.fields.live.lookup strict,resolved,
    ⟨i,u,args,bag,given,create,new⟩,⟨f,reg,complete,value⟩,rfl⟩,Shift.opening built,
    TemporalMerge.allocated r.host a value new,
    (same bag.kept a).trans (grow new.2.2.2.2.2.2 a c.p.system new.2.1)⟩

end JsProof.Test262.TemporalMove
