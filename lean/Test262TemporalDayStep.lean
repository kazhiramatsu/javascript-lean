import Test262TemporalDaySyntax

/-!
A successful replacement allocates an independent branded receiver.
RangeError goes through the realm's constructor and leaves all calendar
slots intact. A previously bound identifier can be used by later calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalDay
open Objects.Temporal Objects.Temporal.Civil

open Objects
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
abbrev Host := TemporalMerge.Realm

def Trial.check (p : Params) (v : DateValue) (x : Trial) : Bool :=
  match x.expect,x.edit.apply v p.system p.kind x.reject with
  | none, some .rangeError => true
  | some e, some (.normal out) => e.ok p out
  | _,_ => false

def Trial.args (x : Trial) (i opt : ObjectId) : List Objects.Value :=
  if x.reject then [.object i,.object opt] else [.object i]

variable {S : Type} {w t a : World S} {r : Host} {p : Params} {v : DateValue}
  {store later other : Calendars} {id opt j : ObjectId} {x : Trial}

structure Extension (w : World S) (store : Calendars) (t : World S) (later : Calendars) : Prop where
  kept : w.extendsHeap t
  slots : ∀ {r p v i}, At r p v w store i → At r p v t later i

theorem same (keep : w.extendsHeap t) (store : Calendars) : Extension w store t store :=
  ⟨keep,fun h => h.keep keep⟩

theorem grow (keep : w.extendsHeap t) (store : Calendars) (s : Civil.System)
    (fresh : w.heap.node j = none) : Extension w store t (put store j s) := by
  refine ⟨keep,?_⟩
  intro h q u i atI
  have e := atI.keep keep
  refine ⟨e.node,e.slot,e.brand,?_⟩
  rw [put,ite_eq_right (atI.fresh fresh),e.calendar]

theorem Extension.trans (e : Extension w store t later) (f : Extension t later a other) :
    Extension w store a other :=
  ⟨World.append e.kept f.kept,fun h => f.slots (e.slots h)⟩

inductive Result (r : Host) (p : Params) (v : DateValue) (id : ObjectId)
    (w : World S) (store : Calendars) : Trial → World S → Calendars → Prop where
  | normal {u b out expected j t}
      (answer : Applied u v p.system p.kind b (.normal out))
      (invoke : w.create r.prototype (out.payload p.kind) = some (j,t))
      (new : World.Created w r.prototype (out.payload p.kind) j t)
      (different : id ≠ j)
      (slot : At r p out t (put store j p.system) j)
      (read : Observed expected p out) :
      Result r p v id w store ⟨u,b,some expected⟩ t (put store j p.system)
  | throws {u t}
      (answer : Applied u v p.system p.kind true .rangeError)
      (caught : TemporalTypes.Caught r.base r.typeError w t .range) :
      Result r p v id w store ⟨u,true,none⟩ t store

structure Step (r : Host) (p : Params) (v : DateValue) (id opt : ObjectId)
    (w : World S) (store : Calendars) (x : Trial) (t : World S) (later : Calendars) : Prop where
  receiver : At r p v w store id
  lookup : ∀ call, Get call w.heap id (GeneratorMeta.key "with") (.object id) 2
    (.normal (.object r.fn),w.heap)
  arguments : ∃ i u, Prepared r.base w (property x.edit.fields) i u ∧ OptionAt r.base u opt ∧
    (∀ next : ObjectId → List Objects.Value → Heap S → Option (Outcome S Unit),
      enter u.slots (.require p.kind.family) (.object id) (x.args i opt) u.heap next =
        next id (x.args i opt) u.heap) ∧ Result r p v id u store x t later
  kept : Extension w store t later

theorem step (before : Ready r p v id opt w store) (ok : x.check p v) :
    ∃ t later, Step r p v id opt w store x t later := by
  obtain ⟨i,u,args⟩ := prepare before.live.clean (property x.edit.fields)
  have mid := before.keep args.kept
  have lookup := before.receiver.method before.live
  obtain ⟨edit,reject,expect⟩ := x
  cases h : edit.apply v p.system p.kind reject with
  | none => cases expect <;> simp only [Trial.check,h] at ok <;> contradiction
  | some a =>
    obtain ⟨supplied,complete,answer⟩ := applied h
    cases answer with
    | rejected choice reason =>
      cases expect with
      | some e => simp only [Trial.check,h] at ok; contradiction
      | none =>
        obtain ⟨t,caught,keep⟩ := TemporalTypes.caught mid.live.global .range
        exact ⟨t,store,before.receiver,lookup,
          ⟨i,u,args,mid.options,mid.receiver.enter _,
            .throws ⟨supplied,complete,.rejected choice reason⟩ caught⟩,
          same (World.append args.kept keep) store⟩
    | @returned _ _ out choice exactInput built =>
      cases expect with
      | none => simp only [Trial.check,h] at ok; contradiction
      | some e =>
        simp only [Trial.check,h] at ok
        obtain ⟨j,t,made,new⟩ := World.created u r.prototype built.projection.valid
        have keep := grow new.2.2.2.2.2.2 store p.system new.2.1
        exact ⟨t,put store j p.system,before.receiver,lookup,
          ⟨i,u,args,mid.options,mid.receiver.enter _,
            .normal ⟨supplied,complete,.returned choice exactInput built⟩ made new
              (mid.receiver.fresh new.2.1) (allocated r store built new) (observed built ok)⟩,
          (same args.kept store).trans keep⟩

end JsProof.Test262.TemporalDay
