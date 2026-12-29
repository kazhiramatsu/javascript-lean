import Test262TemporalMoveBind

/-!
Statement effects in source order. Rejection tests require a caught
RangeError. Successful tests require exactly the observed calendar,
era, time, month code, and reference-day data from the helper call.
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
open TemporalMerge (Observed options)
open TemporalBoundary (observed)
open Shift (unpack requireTrue)
variable {strict : Bool} {xs : List Statement} {m : Mode}
  {src first second : Key} {exp : Expected} {y : Scratch} {head : Statement}

def Effect (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S)
    (a : Calendars) (f : Env) (t : World S) (b : Calendars) : Statement → Prop
  | .calendar => Initialized (.script strict) e cal (str c.p.system.name) f ∧ t = w ∧ b = a
  | .options =>
    let i := w.heap.nodes.length
    t = w.push (options r.base) none ∧ b = a ∧ OptionAt r.base t i ∧
      Initialized (.script strict) e policy (.object i) f
  | .duration k d => ∃ i, Constructed strict r d w i t ∧ b = a ∧
      Initialized (.script strict) e k (.object i) f
  | .date k x => ∃ i v, Made strict r c e x w a i v t b ∧
      Initialized (.script strict) e k (.object i) f
  | .inspect src expected => f = e ∧ ∃ i v,
      Receiver strict r c e w a i v t b src ∧ Shift.Valid c.p.system c.p.kind v ∧
      At r.host c.p v t b i ∧ Observed expected c.p v
  | .normal call expected => f = e ∧ ∃ v,
      Invoked strict r c e w a call (.normal v) t b ∧ Observed expected c.p v
  | .rejected call => f = e ∧ call.reject = true ∧ Invoked strict r c e w a call .rangeError t b
  | .roundTrip mode fromDate x y expected => ∃ i v,
      Twice strict r c e w a fromDate x y i v t b ∧ ResultBinding strict e i f mode ∧
      Observed expected c.p v

def Progress (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S)
    (a : Calendars) (head : Statement) (xs : List Statement) (next : Store) :=
  ∃ f t b, Effect strict r c e w a f t b head ∧ Extension w a t b ∧
    Scope next f xs ∧ State r c next f t b

theorem calendarStep (strict : Bool) (s : State r c st e w a)
    (sc : Scope st e (.calendar::xs)) :
    Progress strict r c e w a .calendar xs (st.insert cal .calendar) := by
  have rep : Represents r c w a .calendar (str c.p.system.name) := rfl
  obtain ⟨f,start,more,post⟩ := bind (k := cal) strict sc s rfl rfl rep
  exact ⟨f,w,a,⟨start,rfl,rfl⟩,same (World.unchanged _) _,more,post⟩

theorem optionsStep (strict : Bool) (s : State r c st e w a)
    (sc : Scope st e (.options::xs)) :
    Progress strict r c e w a .options xs (st.insert policy .options) := by
  let i := w.heap.nodes.length
  let t := w.push (options r.base) none
  obtain ⟨_,node,slot,keep⟩ := w.push_state (options r.base) none
  have opt : OptionAt r.base t i := ⟨node,slot⟩
  have ex := same keep a
  obtain ⟨f,start,more,post⟩ := bind (k := policy) (item := .options) (arg := .object i)
    strict sc (s.extend ex) rfl rfl opt
  exact ⟨f,t,a,⟨rfl,rfl,opt,start⟩,ex,more,post⟩

theorem durationStep (strict : Bool) (s : State r c st e w a)
    (sc : Scope st e (.duration k d::xs)) (ok : d.duration.valid) :
    Progress strict r c e w a (.duration k d) xs (st.insert k (.duration d)) := by
  obtain ⟨i,t,new,span,ex⟩ := construct strict s (d := d) ok
  obtain ⟨f,start,more,post⟩ := bind (k := k) (item := .duration d) (arg := .object i)
    strict sc (s.extend ex) rfl rfl span
  exact ⟨f,t,a,⟨i,new,rfl,start⟩,ex,more,post⟩

theorem dateStep (strict : Bool) (s : State r c st e w a)
    (sc : Scope st e (.date k x::xs)) (ok : make c st x = some v) :
    Progress strict r c e w a (.date k x) xs (st.insert k (.date v)) := by
  obtain ⟨i,t,b,build,valid,atI,ex⟩ := made strict s ok
  obtain ⟨f,start,more,post⟩ := bind (k := k) (item := .date v) (arg := .object i)
    strict sc (s.extend ex) rfl rfl ⟨valid,atI⟩
  exact ⟨f,t,b,⟨i,v,build,start⟩,ex,more,post⟩

end JsProof.Test262.TemporalMove
