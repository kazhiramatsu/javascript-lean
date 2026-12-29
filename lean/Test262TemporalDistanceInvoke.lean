import Test262TemporalDistanceCall

/-!
The receiver expression runs first. Resolve the method on its prototype
before evaluating the second date. Either date can be a lexical reference
or a fresh conversion from a property bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Store State seek storedDate Scope)
open Options (Measure)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalMove (Operand left receiver Receiver)
open TemporalOptions (Request)
open TemporalMerge (put)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {strict : Bool} {x : Text} {unit : Measure}

variable {call : Call}

def Invoked (strict : Bool) (r : Host) (c : Context) (e : Env) (w : World S) (a : Calendars)
    (call : Call) (d : Amount) (t : World S) (b : Calendars) : Prop :=
  ∃ i v u h j z m s, Receiver strict r.prior c e w a i v u h call.first ∧
    At r.host c.p v u h i ∧
    TemporalBuiltin.Resolved strict u.heap r.root (r.member c.sub)
      (.method c.p.kind.family.name true (method c.sub)) ∧
    r.calls (r.member c.sub) = true ∧
    (∀ fn, Get fn u.heap i (key (method c.sub)) (.object i) 2
      (.normal (.object (r.member c.sub)),u.heap)) ∧
    Receiver strict r.prior c e u h j z m s call.second ∧
    Returns r c i j v z m s call d t b

theorem invoked (strict : Bool) (live : Live r c.p w) (s : State r.prior c st e w a)
    (ok : compute c st call = some d) :
    ∃ t b, Invoked strict r c e w a call d t b ∧ Extension w a t b := by
  unfold compute at ok
  obtain ⟨v,src,ok⟩ := Shift.unpack ok
  obtain ⟨z,other,ok⟩ := Shift.unpack ok
  obtain ⟨i,u,h,first,va,slot,wu⟩ := receiver strict s src
  have after := live.keep wu.kept
  obtain ⟨j,m,store,second,vb,atJ,um⟩ := receiver strict (s.extend wu) other
  obtain ⟨t,b,result,mt⟩ := returns (after.keep um.kept) (um.slots slot) atJ va vb ok
  refine ⟨t,b,⟨i,v,u,h,j,z,m,store,first,slot,after.resolved strict _,
    (after.operation _).2,?_,second,result⟩,wu.trans (um.trans mt)⟩
  intro fn
  obtain ⟨o,node,own⟩ := (after.operation c.sub).1
  exact ⟨_,Search.parent slot.node rfl rfl (.own node own),Objects.Read.data⟩

theorem Returns.recovers (h : Returns r c i j v z w a call d t b) :
    Shift.Applied c.p.system c.p.kind v d c.sub false (.normal z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,result,_⟩ := h.entered
  exact result.recovers

theorem Returns.exactFields (h : Returns r c i j v z w a call d t b) :
    call.args = d.duration.fields.map TemporalConstruct.Literal.integer :=
  TemporalHelpers.duration_result h.outcome

end JsProof.Test262.TemporalDistance
