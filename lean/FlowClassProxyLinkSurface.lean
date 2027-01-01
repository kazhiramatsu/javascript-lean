import FlowClassProxyLinkLayer

/-! Run the request's target and any proposed parent in source
    order. Only normal completions pass through the Object or
    Reflect result conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def answer (reflect : Bool) (i : ObjectId) (m : Method) (v : V) : Work :=
  if reflect then result v else
  match m with
  | .set | .prevent => fetch (asFlag v) fun b =>
    if b then result (.object i) else failure (.returnedFalse m)
  | _ => result v

theorem answer_effect (reflect i m v s) :
    Same (answer reflect i m v) s (adapt reflect i m v s) := by
  cases reflect with
  | true => rfl
  | false =>
    cases m with
    | set | prevent =>
      apply Same.fetch
      intro b
      cases b <;> rfl
    | _ => rfl

def request (req : Request) : Code (ObjectId × Query) :=
  (term [] req.owner).bind fun
  | .object i =>
    match req.op,req.argument with
    | .get,none => .done (i,.get)
    | .set,some arg => (term [] arg).bind fun v =>
      fetch (asProto v) fun p => .done (i,.set p)
    | .extensible,none => .done (i,.extensible)
    | .prevent,none => .done (i,.prevent)
    | _,_ => .blocked "unexpected argument list"
  | _ => .blocked "object target required"

def pair (r : ObjectId × Query × World) : (ObjectId × Query) × World :=
  ((r.1,r.2.1),r.2.2)

theorem request_effect (req s) :
    Flow.Linear.effect (request req) s = (query s req).map pair := by
  rw [request,sequence,term_effect,query]
  cases s.term [] req.owner with
  | none => rfl
  | some r =>
    rcases r with ⟨v,t⟩
    cases v with
    | object i =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases req.op <;> cases req.argument <;> try rfl
      rename_i arg
      dsimp only
      rw [sequence,term_effect]
      cases t.term [] arg with
      | none => rfl
      | some r =>
        rcases r with ⟨w,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases asProto w <;> rfl
    | _ => rfl

def applyRequest (req : Request) : Work :=
  (request req).bind fun r => next (method r.1 r.2) (answer req.reflect r.1 r.2.method)

theorem applied (req s) : Same (applyRequest req) s (invoke s req) := by
  rw [Same,applyRequest,sequence,request_effect,invoke]
  cases query s req with
  | none => rfl
  | some r =>
    rcases r with ⟨i,q,t⟩
    exact (method_effect i q t).then_do (answer_effect req.reflect i q.method)

theorem invoke_iff {req s r es t} :
    Finished (applyRequest req) s r es t ↔ Invoked s req (r,es,t) :=
  (applied req s).trace.trans ProxyPrototype.invoke_iff

theorem false_result (i : ObjectId) (t : World) :
    Finished (answer true i .set (flag false)) t (.normal (flag false)) [] t ∧
    Finished (answer false i .set (flag false)) t (.abrupt (.returnedFalse .set)) [] t :=
  ⟨(answer_effect ..).trace.mpr surface_difference.1,
    (answer_effect ..).trace.mpr surface_difference.2⟩

end JsProof.Test262.ProxyPrototype.LinkFlow
