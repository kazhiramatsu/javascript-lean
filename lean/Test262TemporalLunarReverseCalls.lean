import Test262TemporalLunarReverseCompute

/-!
Read add and subtract from the inherited method slots. The expectation
uses the existing start object when no correction is needed. Otherwise
construct a fresh month bag and a fresh expected date.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarReverse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLunarDelta (Row table allowed room bag payload Built build Live family)
open TemporalLunarDelta (readAll allRead dateFields durationFields numeric)
open TemporalBoundary.Parser (method)

variable {q : Program} {x : Row} {a b c d : DateValue} {duration : Amount}
  {S : Type} {w t u : World S} {r : Host} {fn i j k : ObjectId}

def copied (q : Program) (x : Row) : Enumerate.Fields :=
  dateFields x.start ++ [(ascii "calendar", .primitive (.text (ascii q.system.name)))]

def months (q : Program) : Enumerate.Fields :=
  [(ascii "months",numeric q.months)]

structure DateAt (r : Host) (w : World S) (a : DateValue) (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some (r.prototype .date)}
  slot : w.internal i = some (payload .date a)
  brand : w.slots i .date

theorem atDate (done : Built r w .date a i t) : DateAt r t a i :=
  ⟨done.1.2.2.1,done.1.2.2.2.1,done.2⟩

theorem DateAt.keep (h : DateAt r w a i) (ex : w.extendsHeap t) : DateAt r t a i := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_⟩
  rw [World.slots,slot]
  exact h.brand

structure Operation (strict : Bool) (r : Host) (w : World S) (i : ObjectId) (sub : Bool) :
    Prop where
  resolves : TemporalBuiltin.Resolved strict w.heap r.root (r.op sub)
    (.method Family.date.name true (method sub))
  found : ∀ call, Get call w.heap i (GeneratorMeta.key (method sub)) (.object i) 2
    (.normal (.object (r.op sub)),w.heap)
  callable : r.calls (r.op sub)
  receiver : w.slots i .date

theorem lookup (strict sub : Bool) (live : Live r fn q.params w)
    (here : DateAt r w a i) : Operation strict r w i sub := by
  obtain ⟨⟨proto,node,own⟩,f⟩ := live.methods.before.method sub
  refine ⟨(live.methods.before.resolved strict sub).1,?_,f,here.brand⟩
  intro call
  exact ⟨_,Search.parent here.node rfl rfl (.own node own),Objects.Read.data⟩

def Argument (r : Host) (w : World S) (fs : Enumerate.Fields) (u : World S) :=
  u = w.push (bag r fs) none ∧ allRead u.heap w.heap.nodes.length fs

theorem literal (r : Host) (w : World S) {fs : Enumerate.Fields} (ok : TagOrder.ordinary fs) :
    ∃ u, Argument r w fs u ∧ w.extendsHeap u :=
  ⟨_,⟨rfl,readAll (w.heap.node_allocate _) ok⟩,World.push_preserves ..⟩

def Reference (strict : Bool) (r : Host) (q : Program) (x : Row) (a b d : DateValue)
    (i : ObjectId) (w t : World S) : Prop :=
  if correct q x b then
    Operation strict r w i true ∧ ∃ u j, Argument r w (months q) u ∧
      Built r u .date d j t ∧ DateAt r t d j ∧ i ≠ j
  else t = w ∧ d = a ∧ DateAt r t d i

theorem reference (strict : Bool) (live : Live r fn q.params w)
    (date : DateAt r w a i) (h : Result q x a b c d) :
    ∃ t, Reference strict r q x a b d i w t ∧ w.extendsHeap t := by
  have chosen := h.selected
  have valid := (chosen.valid h.forward.input).projection.valid
  unfold Reference
  unfold Expected at chosen
  by_cases adjust : correct q x b
  · have ok : TagOrder.ordinary (months q) := by rfl
    obtain ⟨u,arg,ex⟩ := literal r w ok
    obtain ⟨j,t,built,kept⟩ := build (a:=d) (k:=.date) r u valid
    refine ⟨t,?_,World.append ex kept⟩
    rw [ite_eq_left adjust]
    refine ⟨lookup strict true live date,u,j,arg,built,atDate built,?_⟩
    have free := built.1.2.1
    intro eq
    rw [← eq,(date.keep ex).node] at free
    contradiction
  · rw [ite_eq_right adjust] at chosen
    refine ⟨w,?_,World.unchanged w⟩
    rw [ite_eq_right adjust,chosen]
    exact ⟨rfl,rfl,date⟩

end JsProof.Test262.TemporalLunarReverse
