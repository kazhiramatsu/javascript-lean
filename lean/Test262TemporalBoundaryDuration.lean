import Test262TemporalBoundaryRealm

/-!
A duration argument is reused by identity on the way out. A call to
negated checks that same receiver and creates a distinct duration.
An object literal with a days field has no Temporal internal slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)

structure Span (r : Host) (d : Amount) (w : World S) (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some r.durationProto}
  slot : w.internal i = some (.duration d.duration)
  brand : w.slots i .duration

structure NewSpan (r : Host) (d : Amount) (w : World S) (i : ObjectId) (t : World S) : Prop where
  create : w.create (fun _ => r.durationProto) (.duration d.duration) = some (i,t)
  created : World.Created w (fun _ => r.durationProto) (.duration d.duration) i t
  span : Span r d t i
  kept : w.extendsHeap t

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}

theorem newSpan (r : Host) (w : World S) (ok : d.duration.valid) :
    ∃ i t, NewSpan r d w i t := by
  obtain ⟨i,t,made,new⟩ := World.created w (fun _ => r.durationProto)
    (v := .duration d.duration) ok
  exact ⟨i,t,made,new,⟨new.2.2.1,new.2.2.2.1,new.2.2.2.2.1⟩,new.2.2.2.2.2.2⟩

theorem Span.keep (h : Span r d w i) (ex : w.extendsHeap t) : Span r d t i := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_⟩
  rw [World.slots,slot,h.slot]
  rfl

structure Reversed (r : Host) (d : Amount) (i : ObjectId) (w : World S)
    (j : ObjectId) (t : World S) : Prop where
  initial : Span r d w i
  lookup : ∀ call, Get call w.heap i (key "negated") (.object i) 2
    (.normal (.object r.negate),w.heap)
  enter : ∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
    Objects.Temporal.enter w.slots (.require .duration) (.object i) [] w.heap next =
      next i [] w.heap
  result : NewSpan r d.negated w j t
  fresh : i ≠ j
  preserved : Span r d t i

theorem reversed (live : Live r p w) (h : Span r d w i) (ok : d.negated.duration.valid) :
    ∃ j t, Reversed r d i w j t := by
  obtain ⟨j,t,made⟩ := newSpan r w ok
  refine ⟨j,t,h,?_,accepted h.brand _ _,made,?_,h.keep made.kept⟩
  · intro call
    obtain ⟨o,node,own⟩ := live.negate
    exact ⟨_,Search.parent h.node rfl rfl (.own node own),Objects.Read.data⟩
  · intro eq
    have fresh := made.created.2.1
    rw [← eq,h.node] at fresh
    contradiction

def num (n : Int) : V := .primitive (.number (.ofInt n))

def dayBag (r : Host) (n : Int) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "days") (.data (num n) true true true)

structure Bag (r : Host) (n : Int) (w : World S) (i : ObjectId) (t : World S) : Prop where
  id : i = w.heap.nodes.length
  heap : t = w.push (dayBag r n) none
  node : t.heap.node i = some (dayBag r n)
  slot : t.internal i = none
  get : ∀ call, Get call t.heap i (key "days") (.object i) 1 (.normal (num n),t.heap)
  kept : w.extendsHeap t

theorem bag (r : Host) (n : Int) (w : World S) : ∃ i t, Bag r n w i t := by
  obtain ⟨_,node,slot,keep⟩ := World.push_state w (dayBag r n) none
  exact ⟨_,_,rfl,rfl,node,slot,fun _ =>
    ⟨_,Search.own node (Object.own_put _ _ _),Objects.Read.data⟩,keep⟩

end JsProof.Test262.TemporalBoundary
