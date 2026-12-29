import Test262TemporalBoundaryDuration

/-!
A call first looks up the date method. Its argument is evaluated
before brand checking. A reused object, a new duration and a days
literal are distinguished in the trace.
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

inductive Source where
  | literal (sub forward : Bool)
  | span (id : ObjectId) (duration : Amount) (negate : Bool)

def Source.amount : Source → Amount
  | .literal sub forward => one sub forward
  | .span _ d back => d.orient back

def Source.ready (r : Host) (w : World S) : Source → Prop
  | .literal _ _ => True
  | .span i d _ => Span r d w i

inductive Supplied (r : Host) (w : World S) : Source → ObjectId → World S → Prop where
  | literal (h : Bag r (one sub forward).days w i u) : Supplied r w (.literal sub forward) i u
  | direct (h : Span r d w i) : Supplied r w (.span i d false) i w
  | negate (h : Reversed r d i w j u) : Supplied r w (.span i d true) j u

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {src : Source}

theorem Source.keep (h : src.ready r w) (ex : w.extendsHeap t) : src.ready r t := by
  cases src with
  | literal => trivial
  | span => exact Span.keep h ex

theorem supplied (h : src.ready r w) (live : Live r p w) (ok : src.amount.duration.valid) :
    ∃ i u, Supplied r w src i u ∧ w.extendsHeap u := by
  cases src with
  | literal sub forward =>
    obtain ⟨i,u,b⟩ := bag r (one sub forward).days w
    exact ⟨i,u,.literal b,b.kept⟩
  | span i d back =>
    cases back with
    | false => exact ⟨_,_,.direct h,World.unchanged _⟩
    | true =>
      obtain ⟨j,u,rev⟩ := reversed live (d := d) (i := i) h ok
      exact ⟨j,u,.negate rev,rev.result.kept⟩

structure Invoke (r : Host) (p : Params) (sub : Bool) (id : ObjectId) (v : DateValue)
    (src : Source) (w : World S) (c : Calendars) (j : ObjectId) (z : DateValue)
    (t : World S) (b : Calendars) : Prop where
  receiver : At r.host p v w c id
  lookup : ∀ call, Get call w.heap id (key (Parser.method sub)) (.object id) 2
    (.normal (.object (r.op sub)),w.heap)
  call : ∃ i u, Supplied r w src i u ∧
    (∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter u.slots (.require p.kind.family) (.object id) [.object i] u.heap next =
        next id [.object i] u.heap) ∧
    u.create r.prototype (z.payload p.kind) = some (j,t) ∧
    World.Created u r.prototype (z.payload p.kind) j t ∧ b = put c j p.system
  result : Step p sub v src.amount z
  fresh : id ≠ j
  slot : At r.host p z t b j
  preserved : Extension w c t b

theorem invoke (live : Live r p w) (slot : At r.host p v w c id)
    (ready : src.ready r w) (step : Step p sub v src.amount z) :
    ∃ j t b, Invoke r p sub id v src w c j z t b := by
  obtain ⟨i,u,arg,ex⟩ := supplied ready live (Bool.and_eq_true_iff.mp step.amount).1
  obtain ⟨j,t,made,new⟩ := World.created u r.prototype step.kept.projection.valid
  have mid := slot.keep ex
  refine ⟨j,t,put c j p.system,slot,?_,⟨i,u,arg,mid.enter _,made,new,rfl⟩,step,
    mid.fresh new.2.1,?_,(same ex c).trans (grow new.2.2.2.2.2.2 c p.system new.2.1)⟩
  · intro call
    obtain ⟨o,node,own⟩ := (live.method sub).1
    exact ⟨_,Search.parent slot.node rfl rfl (.own node own),Objects.Read.data⟩
  · obtain ⟨_,_,node,internal,brand,_⟩ := new
    rw [step.kept.projection.family] at node brand
    exact ⟨node,internal,brand,ite_eq_left rfl⟩

end JsProof.Test262.TemporalBoundary
