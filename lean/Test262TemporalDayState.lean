import Test262TemporalDayScope

/-!
Relate each symbolic date binding to the live object at its lexical
address. A constructor reads the script's calendar and options. The
original bindings survive subsequent constructors and method calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalDay
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)

abbrev Dates := Key → Option DateValue

def bind (d : Dates) (k : Key) (v : DateValue) : Dates :=
  fun q => if k = q then some v else d q

structure State (r : Host) (p : Params) (opt : ObjectId) (d : Dates)
    (e : Env) (w : World S) (store : Calendars) : Prop where
  live : Live r p w
  calendar : bound e (key "calendar") (str p.system.name)
  options : bound e (key "options") (.object opt)
  policy : OptionAt r.base w opt
  date : ∀ {k v}, d k = some v → ∃ i, bound e k (.object i) ∧ At r p v w store i

variable {S : Type} {w t : World S} {r : Host} {p : Params} {v : DateValue}
  {store later : Calendars} {i opt : ObjectId} {e f : Env} {k : Key}
  {d : Dates} {g : Goal} {input : Fields}

theorem State.extend (s : State r p opt d e w store) (ex : Extension w store t later) :
    State r p opt d e t later := by
  refine ⟨s.live.keep ex.kept,s.calendar,s.options,s.policy.keep ex.kept,?_⟩
  intro name a found
  obtain ⟨j,b,c⟩ := s.date found
  exact ⟨j,b,ex.slots c⟩

theorem State.add (s : State r p opt d e w store) (init : Initialized g e k (.object i) f)
    (ref : At r p v w store i) : State r p opt (bind d k v) f w store := by
  refine ⟨s.live,init.keeps s.calendar,init.keeps s.options,s.policy,?_⟩
  intro q a found
  unfold bind at found
  split at found
  · next eq =>
    cases found
    subst q
    exact ⟨i,init.now,ref⟩
  · obtain ⟨j,b,c⟩ := s.date found
    exact ⟨j,init.keeps b,c⟩

structure Constructed (strict : Bool) (r : Host) (p : Params) (opt : ObjectId)
    (input : Fields) (v : DateValue) (e : Env) (w : World S) (store : Calendars)
    (i : ObjectId) (t : World S) : Prop where
  factory : TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory
  calendar : e.read (.script strict) (key "calendar") = some (str p.system.name)
  options : e.read (.script strict) (key "options") = some (.object opt)
  reads : ∃ j a, Prepared r.base w (origin p input) j a ∧ OptionAt r.base a opt ∧
    a.create r.prototype (v.payload p.kind) = some (i,t) ∧
    World.Created a r.prototype (v.payload p.kind) i t
  resolved : Resolved (input.prepare p.system.eras p.kind) p.system p.kind v
  fresh : At r p v t (put store i p.system) i
  kept : Extension w store t (put store i p.system)

theorem construct (strict : Bool) (s : State r p opt d e w store)
    (hit : createDate p.system p.kind input = some v) :
    ∃ i t, Constructed strict r p opt input v e w store i t := by
  have built := (Civil.created hit).2
  obtain ⟨j,a,args⟩ := prepare s.live.clean (origin p input)
  obtain ⟨id,t,made,new⟩ := World.created a r.prototype built.projection.valid
  have keep := grow new.2.2.2.2.2.2 store p.system new.2.1
  exact ⟨id,t,s.live.lookup strict,(s.calendar.read _).1,(s.options.read _).1,
    ⟨j,a,args,s.policy.keep args.kept,made,new⟩,built,allocated r store built new,
    (same args.kept store).trans keep⟩

end JsProof.Test262.TemporalDay
