import Test262TemporalMergeStep

/-!
Execute the initial call followed by all normal and abrupt trials.
Reuse the same binding and heap throughout. The final state preserves
all original objects, the options bag and the original branded value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

open Objects

def all (p : Params) (v : DateValue) : List Trial → Bool
  | [] => true
  | x :: xs => x.check p v && all p v xs

inductive Runs (r : Realm) (p : Params) (v : DateValue) (id opt : ObjectId) :
    World S → Calendars → List Trial → World S → Calendars → Prop where
  | done : Runs r p v id opt w store [] w store
  | more : Step r p v id opt w store x t next →
    Runs r p v id opt t next xs u later → Runs r p v id opt w store (x::xs) u later

variable {S : Type} {w t : World S} {r : Realm} {p : Params} {v : DateValue}
  {store : Calendars} {id opt : ObjectId}

theorem runs (before : Ready r p v id opt w store) {xs : List Trial} (ok : all p v xs) :
    ∃ t later, Runs r p v id opt w store xs t later ∧
      w.extendsHeap t ∧ Ready r p v id opt t later := by
  induction xs generalizing w store with
  | nil => exact ⟨w,store,.done,w.unchanged,before⟩
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mid,next,h⟩ := step before one
    obtain ⟨t,later,tail,e,post⟩ := ih h.original rest
    exact ⟨t,later,.more h tail,World.append h.kept e,post⟩

structure Initial (strict : Bool) (r : Realm) (p : Program) (v : DateValue)
    (w : World S) (store : Calendars) (id opt : ObjectId) (t : World S) : Prop where
  options : opt = w.heap.nodes.length
  build :
    let a := w.push (TemporalMerge.options r.base) none
    OptionAt r.base a opt ∧
      TemporalBuiltin.Resolved strict a.heap r.root r.factory p.params.factory ∧
      ∃ j b, Prepared r.base a (origin p.params p.input) j b ∧ OptionAt r.base b opt ∧
        b.create r.prototype (v.payload p.kind) = some (id,t) ∧
        World.Created b r.prototype (v.payload p.kind) id t
  created : Resolved (p.input.prepare p.system.eras p.kind) p.system p.kind v
  read : Observed p.initial p.params v
  kept : w.extendsHeap t
  ready : Ready r p.params v id opt t (put store id p.system)

theorem initial {p : Program} (strict : Bool) (live : Live r p.params w) (store : Calendars)
    (hit : createDate p.system p.kind p.input = some v) (ok : p.initial.ok p.params v) :
    ∃ id opt t, Initial strict r p v w store id opt t := by
  have built := (Civil.created hit).2
  let opt := w.heap.nodes.length
  let a := w.push (options r.base) none
  obtain ⟨_,node,slot,e⟩ := w.push_state (options r.base) none
  have opts : OptionAt r.base a opt := ⟨node,slot⟩
  obtain ⟨j,b,args⟩ := prepare (live.keep e).clean (origin p.params p.input)
  obtain ⟨id,t,made,new⟩ := World.created b r.prototype built.projection.valid
  have pre := World.append args.kept new.2.2.2.2.2.2
  have keep := World.append e pre
  exact ⟨id,opt,t,rfl,⟨opts,(live.keep e).lookup strict,j,b,args,opts.keep args.kept,made,new⟩,
    built,observed built ok,keep,live.keep keep,allocated r store built new,opts.keep pre⟩

end JsProof.Test262.TemporalMerge
