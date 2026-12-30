import Test262TemporalIntervalAlias

/-!
Extract the actual Duration allocation from the calendar calculation. The following variable read must return that same object, and the lexical date bindings survive every write.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInterval
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span Start)
open TemporalDay (Extension same grow Initialized bound Pending)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove (Context Store State storedDate Operand)
open TemporalDistance (Call method compute Host Live)
open TemporalLex (Tokens take string)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {c : Context} {st last : Store} {e f : Env}
  {w t u : World S} {a b : Calendars} {x : Binding} {xs : List Action}
  {i j : ObjectId} {v : DateValue} {k : Key} {strict : Bool} {d : Amount}
  {call : Call} {mode : Save}

open TemporalDistance (Invoked)
open TemporalBoundary (NewSpan)

/-- Retain the returned object, the exact duration fields and the
    inverse shift between the very same two operand identities. -/
structure Returned (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S)
    (a : Calendars) (call : Call) (d : Amount) (t : World S) (b : Calendars)
    (i : ObjectId) : Prop where
  invoked : Invoked strict r c e w a call d t b
  fresh : ∃ u, NewSpan r.prior d u i t
  expected : TemporalHelpers.Matches (.duration d.duration) .duration call.args
  fields : call.args = d.duration.fields.map Literal.integer
  inverse : ∃ first second v z, At r.host c.p v t b first ∧ At r.host c.p z t b second ∧
    Shift.Applied c.p.system c.p.kind v d c.sub false (.normal z)

theorem returned (h : Invoked strict r c e w a call d t b) :
    ∃ i, Returned strict r c e w a call d t b i := by
  obtain ⟨first,v,_,_,second,z,_,_,_,_,_,_,_,_,rec⟩ := id h
  obtain ⟨_,_,_,u,_,i,_,_,_,_,_,_,_,_,_,_,new,_⟩ := rec.entered
  exact ⟨i,h,⟨u,new⟩,rec.outcome,rec.exactFields,
    ⟨first,second,v,z,rec.preserved.1,rec.preserved.2,rec.recovers⟩⟩

def Stored (strict : Bool) (e : Env) (i : ObjectId) (f : Env) : Save → Prop
  | .inline => f = e
  | .declare | .update => Write strict e scratch (.object i) f

theorem stores (strict : Bool) (i : ObjectId) (s : State r.prior c st e w a)
    (sc : Scope e xs) (ok : store st mode = some last) :
    ∃ f, Stored strict e i f mode ∧ Scope f xs ∧ State r.prior c last f w a := by
  cases mode with
  | inline =>
    cases ok
    exact ⟨e,rfl,sc,s.locals rfl (fun h => h)⟩
  | declare | update =>
    have vars : TemporalChain.Vars [scratch] e := by
      intro q hq
      cases hq with
      | head => exact sc.2
      | tail _ t => cases t
    obtain ⟨f,assignment,more⟩ := TemporalChain.write strict (.object i) vars List.mem_cons_self
    rw [store] at ok
    obtain ⟨_,_,endAt⟩ := Shift.unpack ok
    cases endAt
    refine ⟨f,assignment,⟨⟨sc.1.fresh,?_⟩,more _ List.mem_cons_self⟩,s.locals rfl ?_⟩
    · intro k hk
      unfold TemporalDay.found
      rw [assignment.locals]
      exact sc.1.waiting _ hk
    · intro k v hv
      unfold bound TemporalDay.found
      rw [assignment.locals]
      exact hv

end JsProof.Test262.TemporalInterval
