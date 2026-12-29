import Test262TemporalMoveOperand

/-!
Resolve add or subtract on the receiver's prototype before evaluating
the duration. Check the receiver brand again at method entry, after
argument evaluation. A thrown RangeError and a successful return
have different heap effects.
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
open TemporalMerge (put)
variable {strict : Bool} {call : Call} {out : Answer} {reject : Bool}

def Finish (r : Host) (c : Context) (i : ObjectId) (w : World S) (a : Calendars)
    (t : World S) (b : Calendars) : Answer → Prop
  | .rangeError => TemporalTypes.Caught r.base r.typeError w t .range ∧ b = a
  | .normal y => ∃ j, w.create r.prototype (y.payload c.p.kind) = some (j,t) ∧
      World.Created w r.prototype (y.payload c.p.kind) j t ∧ b = put a j c.p.system ∧
      i ≠ j ∧ At r.host c.p y t b j

theorem finish (live : Live r c.p w) (slot : At r.host c.p v w a i)
    (step : Shift.Applied c.p.system c.p.kind v d c.sub reject out) :
    ∃ t b, Finish r c i w a t b out ∧ Extension w a t b := by
  cases out with
  | rangeError =>
    obtain ⟨t,caught,ex⟩ := TemporalTypes.caught live.fields.live.global .range
    exact ⟨t,a,⟨caught,rfl⟩,same ex a⟩
  | normal y =>
    obtain ⟨j,t,created,new⟩ := World.created w r.prototype step.kept.projection.valid
    refine ⟨t,put a j c.p.system,⟨j,created,new,rfl,slot.fresh new.2.1,?_⟩,
      grow new.2.2.2.2.2.2 a c.p.system new.2.1⟩
    obtain ⟨_,_,node,internal,brand,_⟩ := new
    rw [step.kept.projection.family] at node brand
    exact ⟨node,internal,brand,ite_eq_left rfl⟩

def Invoked (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S) (a : Calendars)
    (call : Call) (out : Answer) (t : World S) (b : Calendars) : Prop :=
  ∃ id v u l i d m xs, Receiver strict r c e w a id v u l call.source ∧
    At r.host c.p v u l id ∧
    (∀ fn, Get fn u.heap id (key (TemporalBoundary.Parser.method c.sub)) (.object id) 2
      (.normal (.object (r.op c.sub)),u.heap)) ∧
    Argument strict r e u i d m call.byAmount ∧ Span r d m i ∧
    Arguments strict r e m i call.reject xs ∧
    (∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter m.slots (.require c.p.kind.family) (.object id) xs m.heap next =
        next id xs m.heap) ∧
    Shift.Applied c.p.system c.p.kind v d c.sub call.reject out ∧
    Finish r c id m l t b out

theorem invoked (strict : Bool) (s : State r c st e w a) (ok : compute c st call = some out) :
    ∃ t b, Invoked strict r c e w a call out t b ∧ Extension w a t b := by
  unfold compute at ok
  obtain ⟨v,src,ok⟩ := Shift.unpack ok
  obtain ⟨d,amount,ok⟩ := Shift.unpack ok
  obtain ⟨_,opt,ok⟩ := Shift.unpack ok
  obtain ⟨id,u,l,eval,valid,slot,first⟩ := receiver strict s src
  have mid := s.extend first
  obtain ⟨i,m,arg,span,second⟩ := argument strict mid amount
  have fin := mid.extend second
  obtain ⟨xs,given⟩ := arguments strict fin i (Shift.requireTrue opt)
  have step := Shift.applied valid ok
  have link := slot.keep second.kept
  obtain ⟨t,b,response,last⟩ := finish (c := c) fin.live link step
  refine ⟨t,b,⟨id,v,u,l,i,d,m,xs,eval,slot,?_,arg,span,given,link.enter _,step,response⟩,
    first.trans (second.trans last)⟩
  intro fn
  obtain ⟨o,node,own⟩ := (mid.live.method c.sub).1
  exact ⟨_,Search.parent slot.node rfl rfl (.own node own),Objects.Read.data⟩

theorem Invoked.valid (inv : Invoked strict r c e w a call (.normal v) t b) :
    Shift.Valid c.p.system c.p.kind v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,step,_⟩ := inv
  exact step.kept

theorem Invoked.rejected (inv : Invoked strict r c e w a call .rangeError t b) :
    call.reject = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,step,_⟩ := inv
  exact step.rejects.1

end JsProof.Test262.TemporalMove
