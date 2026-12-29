import Test262TemporalSlotInput

/-!
Evaluate the receiver, arguments and nested options from left to
right. Conversion reads occur after all allocations. Old objects
retain their slots, accessors and heap identities.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type}

def packed (r : Realm) (i : ObjectId) (w : World S) (b : Fields) :=
  w.push (TemporalInfinity.entry r b.props .calendar (.object i)) none

inductive Allocation (r : Realm) (i : ObjectId) (w : World S) :
    Arg → ObjectId → Payload → World S → Prop where
  | constructed : Created r w ⟨x,0⟩ j t → Allocation r i w (.constructed a) j x t
  | bag : Allocation r i w (.bag f b) w.heap.nodes.length x
      (w.push (TemporalInfinity.entry r b.props .calendar (.object i)) none)
  | wrap : Allocation r i w (.relative op b) (packed r i w b).heap.nodes.length x
      ((packed r i w b).push (context r w.heap.nodes.length op) none)

inductive Sequence (r : Realm) (i : ObjectId) :
    World S → List Arg → List ObjectId → List Payload → World S → Prop where
  | nil {w : World S} : Sequence r i w [] [] [] w
  | cons {w t z : World S} : Allocation r i w arg j x t → Sequence r i t es js xs z →
      Sequence r i w (arg::es) (j::js) (x::xs) z

inductive Ready (r : Realm) (w : World S) (i : ObjectId) :
    List Arg → List ObjectId → List Payload → Prop where
  | nil : Ready r w i [] [] []
  | cons : Bound r w i arg j x → Ready r w i es js xs → Ready r w i (arg::es) (j::js) (x::xs)

inductive Reads (w : World S) (i g h : ObjectId) :
    List Arg → List ObjectId → List Payload → Prop where
  | nil : Reads w i g h [] [] []
  | cons : Inspected w i g h arg j x → Reads w i g h es js xs →
      Reads w i g h (arg::es) (j::js) (x::xs)

theorem reserve {x : Payload} {arg : Arg} (r : Realm) (i : ObjectId) (w : World S)
    (ok : arg.value = some x) :
    ∃ j t, Allocation r i w arg j x t ∧ Bound r t i arg j x ∧ w.extendsHeap t := by
  cases arg with
  | constructed a =>
    have good := TemporalConstruct.valid (input := a) ok
    obtain ⟨j,t,made,held,wt⟩ := TemporalRound.create r w (p := ⟨x,0⟩) good.2.2.2
    exact ⟨_,_,.constructed made,.constructed good held,wt⟩
  | bag f b =>
    obtain ⟨_,n,empty,e⟩ := World.push_state w
      (TemporalInfinity.entry r b.props .calendar (.object i)) none
    exact ⟨_,_,.bag,.bag (converted ok) ⟨n,empty⟩,e⟩
  | relative op b =>
    let u := w.push (TemporalInfinity.entry r b.props .calendar (.object i)) none
    obtain ⟨_,n,empty,e⟩ := World.push_state w
      (TemporalInfinity.entry r b.props .calendar (.object i)) none
    obtain ⟨_,node,_,ext⟩ := World.push_state u (context r w.heap.nodes.length op) none
    have bag : BagAt r u b i w.heap.nodes.length := ⟨n,empty⟩
    exact ⟨_,_,.wrap,.wrap (converted ok) (bag.preserved ext) node,World.append e ext⟩

def values : List Arg → Option (List Payload)
  | [] => some []
  | arg::es => do
    let x ← arg.value
    return x :: (← values es)

theorem bind {es xs} (r : Realm) (w : World S) (i : ObjectId)
    (ok : values es = some xs) :
    ∃ js t, Sequence r i w es js xs t ∧ Ready r t i es js xs ∧ w.extendsHeap t := by
  induction es generalizing w xs with
  | nil =>
    cases ok
    exact ⟨_,_,.nil,.nil,World.unchanged _⟩
  | cons a es ih =>
    rw [values] at ok
    obtain ⟨x,h,ok⟩ := Exact.next ok
    obtain ⟨vs,rest,ok⟩ := Exact.next ok
    cases ok
    obtain ⟨j,u,first,one,wu⟩ := reserve r i w h
    obtain ⟨js,t,later,tail,ut⟩ := ih u rest
    exact ⟨_,_,.cons first later,.cons (one.more ut) tail,World.append wu ut⟩

theorem Ready.read {es js xs} {r : Realm} {w : World S} {i g h tag}
    (ready : Ready r w i es js xs) (obj : Tagged r w tag i g h) (clean : TemporalTypes.Clean r w) :
    Reads w i g h es js xs := by
  induction ready with
  | nil => exact .nil
  | cons b _ ih => exact .cons (inspect obj clean b) ih

end JsProof.Test262.TemporalSlot
