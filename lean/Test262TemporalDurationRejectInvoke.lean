import Test262TemporalDurationRejectArgument

/-!
Record the point of abrupt completion. There is a method lookup on
the original receiver, two possible argument lists and a successful
brand check. The observed constructor comes from the new exception.
No operation on the options object precedes the failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

structure Invoke (strict : Bool) (r : Realm) (e : TypeErrorInfo) (c : Call) (i : ObjectId)
    (x : V) (opt : Option Text) (f : Fault) (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn c.site.target
  callable : r.calls r.fn = true
  member : TemporalInvalid.MemberLookup r c.site w i
  called : ∃ args u, Arguments r w x opt args u ∧ TemporalInvalid.Enters c.site u i args ∧
    Failure u c i x f ∧ TemporalTypes.Caught r e u t f

variable {S : Type} {r : Realm} {w t : World S} {s : Site} {e : TypeErrorInfo} {fn i j : ObjectId} {a : Shape} {ks : List Part} {xs : Fields} {d : Duration} {f : Fault} {c : Call} {x : V} {arg : Argument}

theorem invoke (strict : Bool) (opt : Option Text)
    (h : Context r e fn c i w) (ready : Prepared r fn w arg x)
    (ok : expected c arg = some f) :
    ∃ t, Invoke strict r e c i x opt f w t ∧ w.extendsHeap t := by
  obtain ⟨args,u,prepared,ext⟩ := arguments r w x opt
  have next := h.preserved ext
  obtain ⟨t,caught,out⟩ := TemporalTypes.caught next.global f
  have g := h.global.site
  exact ⟨_,⟨g.resolved strict,g.callable,h.ready.method g h.legal.method,_,_,prepared,
    TemporalInvalid.enters next.ready args,failure next (ready.later ext) ok,caught⟩,
    World.append ext out⟩

structure Assertion where
  arg : Argument
  fault : Fault
  deriving Lean.ToExpr

def Assertion.ok (c : Call) (a : Assertion) := decide (expected c a.arg = some a.fault)

def Direct (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : Call) (i : ObjectId) (opt : Option Text) (a : Assertion) (w t : World S) :=
  TemporalInvalid.MemberLookup r c.site w i ∧
    ∃ x u, Evaluate r fn w a.arg x u ∧ Invoke strict r e c i x opt a.fault u t

theorem direct (strict : Bool) (opt : Option Text)
    (h : Context r e fn c i w) {q : Assertion} (ok : q.ok c = true) :
    ∃ t, Direct strict r e fn c i opt q w t ∧ w.extendsHeap t := by
  obtain ⟨x,u,eval,ready,ext⟩ := evaluate r fn w q.arg
  obtain ⟨t,run,out⟩ := invoke strict opt (h.preserved ext) ready (of_decide_eq_true ok)
  exact ⟨t,⟨h.ready.method h.global.site h.legal.method,_,_,eval,run⟩,World.append ext out⟩

end JsProof.Test262.TemporalDurationReject
