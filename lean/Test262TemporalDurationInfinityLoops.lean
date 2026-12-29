import Test262TemporalDurationInfinityCall

/-!
Both sweeps use the same arrays and receiver. The first array is
created only for the nested overflow tests. Its elements are read
again on entry to the observed sweep. Each inner forEach reads the
length of the existing fields array and visits its dense indices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

open TemporalTypes (Available Literal)
open TemporalInfinity (Step Series Along nameValue choiceValue elements element)
open IntrinsicOwn (Reads)
open Assign (lengthKey)
open TemporalFraction (Context)
variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {sign : Sign} {strict : Bool}
  {sym : SymbolId} {probe : Option NumberCounter.Method} {opt : Option Text}

variable {α : Type} {view : α → V} {xs : List α} {step : Step S α}

def Reuse (view : α → V) (xs : List α) (i : ObjectId) (step : Step S α) (w t : World S) :=
  Reads w.heap i lengthKey (.primitive (.number (.ofNat xs.length))) ∧
    Series step (element view i xs.length) w 0 xs t

theorem reuse (items : Available w i xs.length 0 (xs.map view)) (all : Along step xs w) :
    ∃ t, Reuse view xs i step w t ∧ w.extendsHeap t := by
  obtain ⟨t,seq,e⟩ := elements all items
  exact ⟨_,⟨(items.2 _ (World.unchanged _)).1,seq⟩,e⟩

def choices : List (Option Text) := [some (ascii "constrain"),some (ascii "reject")]

def InitOptions (r : Realm) (w : World S) (t : World S) : Option ObjectId → Prop
  | none => t = w
  | some a => Literal r w (choices.map choiceValue) a t

def Kept (w : World S) : Option ObjectId → Prop
  | none => True
  | some a => Available w a choices.length 0 (choices.map choiceValue)

theorem Kept.later {a} (h : Kept w a) (e : w.extendsHeap t) : Kept t a := by
  cases a with
  | none => trivial
  | some a => exact TemporalTypes.Available.later h e

theorem initOptions (r : Realm) (w : World S) (flag : Bool) :
    ∃ a t, InitOptions r w t a ∧ a.isSome = flag ∧ Kept t a ∧ w.extendsHeap t := by
  cases flag with
  | false => exact ⟨none,w,rfl,rfl,trivial,World.unchanged _⟩
  | true =>
    obtain ⟨a,t,init,items,e⟩ := TemporalTypes.literal r w
      (vs := choices.map choiceValue) (by decide)
    rw [List.length_map] at items
    exact ⟨some a,_,init,rfl,items,e⟩

structure ArraysReady (p : Program) (a : Option ObjectId) (b : ObjectId) (w : World S) : Prop where
  present : a.isSome = p.options
  options : Kept w a
  fields : Available w b p.keys.length 0 (p.keys.map nameValue)

variable {a : Option ObjectId} {b : ObjectId}

theorem ArraysReady.later (arr : ArraysReady p a b w) (e : w.extendsHeap t) :
    ArraysReady p a b t :=
  ⟨arr.present,arr.options.later e,arr.fields.later e⟩

def ArraysCreated (r : Realm) (p : Program) (w : World S) (a : Option ObjectId)
    (b : ObjectId) (t : World S) :=
  ∃ u, InitOptions r w u a ∧ a.isSome = p.options ∧ Literal r u (p.keys.map nameValue) b t

theorem arrays (r : Realm) (w : World S) (ok : Checked p) :
    ∃ a b t, ArraysCreated r p w a b t ∧ ArraysReady p a b t ∧ w.extendsHeap t := by
  obtain ⟨a,u,init,same,held,ext⟩ := initOptions r w p.options
  have small : (p.keys.map nameValue).length ≤ Arrays.maxLength := by
    rw [List.length_map]
    exact TemporalDurationReject.small (xs := p.keys) ok.1.size
  obtain ⟨b,t,created,items,e⟩ := TemporalTypes.literal r u small
  rw [List.length_map] at items
  exact ⟨_,_,_,⟨_,init,same,created⟩,⟨same,held.later e,items⟩,World.append ext e⟩

def inner (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (i b : ObjectId)
    (probe : Option NumberCounter.Method) (opt : Option Text) : World S → World S → Prop :=
  Reuse nameValue p.keys b (Attempt strict r sym p i probe opt)

def Sweep (strict : Bool) (r : Realm) (sym : SymbolId) (p : Program) (i b : ObjectId)
    (probe : Option NumberCounter.Method) : Option ObjectId → World S → World S → Prop
  | none => inner strict r sym p i b probe none
  | some a => Reuse choiceValue choices a (inner strict r sym p i b probe)

theorem fields (strict : Bool) (opt : Option Text) (ok : Checked p)
    (arr : ArraysReady p a b w) (ctx : Context r p.subject i w)
    (ready : Prepared p.sign sym w probe) :
    ∃ t, inner strict r sym p i b probe opt w t ∧ w.extendsHeap t := by
  apply reuse arr.fields
  intro k mem z e
  exact attempt strict opt ok (ctx.preserved e) (ready.later e) mem

theorem sweep (strict : Bool) (ok : Checked p) (arr : ArraysReady p a b w)
    (ctx : Context r p.subject i w) (ready : Prepared p.sign sym w probe) :
    ∃ t, Sweep strict r sym p i b probe a w t ∧ w.extendsHeap t := by
  cases a with
  | none => exact fields strict none ok arr ctx ready
  | some a =>
    refine reuse (view := choiceValue) (xs := choices) (i := a) arr.options ?_
    intro opt _ z e
    exact fields strict opt ok (arr.later e) (ctx.preserved e) (ready.later e)

end JsProof.Test262.TemporalDurationInfinity
