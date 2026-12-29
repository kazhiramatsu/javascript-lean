import Test262TemporalMergeRealm

/-!
Each change takes the original receiver, creates a fresh argument
bag and either returns a new branded object or raises a fresh error.
A throwing attempt does not read a missing options argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

open Objects

def Trial.extra : Trial → Fields
  | .normal f _ | .throws f => f

def Trial.args (bagId opt : ObjectId) : Trial → List Objects.Value
  | .normal .. => [.object bagId,.object opt]
  | .throws _ => [.object bagId]

def Trial.check (p : Program) (v : DateValue) (x : Trial) : Bool :=
  match x,Civil.change v p.system p.kind x.extra with
  | .throws _, some .typeError => true
  | .normal _ e, some (.normal out) => e.ok p out
  | _,_ => false

variable {S : Type} {w t : World S} {r : Realm} {p : Program} {v : DateValue}
  {store : Calendars} {id opt : ObjectId} {x : Trial}

structure Ready (r : Realm) (p : Program) (v : DateValue) (id opt : ObjectId)
    (w : World S) (store : Calendars) : Prop where
  live : Live r p w
  receiver : At r p v w store id
  options : OptionAt r.base w opt

theorem Ready.keep (h : Ready r p v id opt w store) (ex : w.extendsHeap t) :
    Ready r p v id opt t store := ⟨h.live.keep ex,h.receiver.keep ex,h.options.keep ex⟩

inductive Result (r : Realm) (p : Program) (v : DateValue) (id opt : ObjectId)
    (w : World S) (store : Calendars) : Trial → World S → Calendars → Prop where
  | normal {input out expected j t}
      (options : OptionAt r.base w opt)
      (answer : Changed v p.system p.kind input (.normal out))
      (invoke : w.create r.prototype (out.payload p.kind) = some (j,t))
      (new : World.Created w r.prototype (out.payload p.kind) j t)
      (different : id ≠ j)
      (slot : At r p out t (put store j p.system) j)
      (read : Observed expected p out) :
      Result r p v id opt w store (.normal input expected) t (put store j p.system)
  | throws {input t}
      (answer : Changed v p.system p.kind input .typeError)
      (caught : TemporalTypes.Caught r.base r.typeError w t .type) :
      Result r p v id opt w store (.throws input) t store

structure Step (r : Realm) (p : Program) (v : DateValue) (id opt : ObjectId)
    (w : World S) (store : Calendars) (x : Trial) (t : World S) (later : Calendars) : Prop where
  receiver : At r p v w store id
  lookup : ∀ call, Get call w.heap id (GeneratorMeta.key "with") (.object id) 2
    (.normal (.object r.fn),w.heap)
  arguments : ∃ i u, Prepared r.base w (property x.extra) i u ∧
    (∀ next : ObjectId → List Objects.Value → Heap S → Option (Outcome S Unit),
      enter u.slots (.require p.kind.family) (.object id) (x.args i opt) u.heap next =
        next id (x.args i opt) u.heap) ∧ Result r p v id opt u store x t later
  kept : w.extendsHeap t
  original : Ready r p v id opt t later

theorem step (before : Ready r p v id opt w store) (ok : x.check p v) :
    ∃ t later, Step r p v id opt w store x t later := by
  obtain ⟨i,u,args⟩ := prepare before.live.clean (property x.extra)
  have mid := before.keep args.kept
  have lookup := before.receiver.method before.live
  cases x with
  | throws input =>
    cases h : Civil.change v p.system p.kind input with
    | none => simp only [Trial.check,Trial.extra,h] at ok; contradiction
    | some c =>
      cases c with
      | normal _ => simp only [Trial.check,Trial.extra,h] at ok; contradiction
      | typeError =>
        obtain ⟨t,caught,keep⟩ := TemporalTypes.caught mid.live.global .type
        exact ⟨t,store,before.receiver,lookup,
          ⟨i,u,args,mid.receiver.enter _,.throws (changed h) caught⟩,
          World.append args.kept keep,mid.keep keep⟩
  | normal input e =>
    cases h : Civil.change v p.system p.kind input with
    | none => simp only [Trial.check,Trial.extra,h] at ok; contradiction
    | some c =>
      cases c with
      | typeError => simp only [Trial.check,Trial.extra,h] at ok; contradiction
      | normal out =>
        simp only [Trial.check,Trial.extra,h] at ok
        have answer := changed h
        cases answer with
        | returned supplied good built =>
          obtain ⟨j,t,made,new⟩ := World.created u r.prototype built.projection.valid
          have keep := new.2.2.2.2.2.2
          have ne := mid.receiver.fresh new.2.1
          have last := mid.keep keep
          exact ⟨t,put store j p.system,before.receiver,lookup,
            ⟨i,u,args,mid.receiver.enter _,.normal mid.options (.returned supplied good built)
              made new ne (allocated r store built new) (observed built ok)⟩,
            World.append args.kept keep,last.live,last.receiver.other ne,last.options⟩

end JsProof.Test262.TemporalMerge
