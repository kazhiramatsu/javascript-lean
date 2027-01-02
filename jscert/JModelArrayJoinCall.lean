import JModelArrayJoinMethod
import FlowClassConcatExpression
import FlowLinearGuard

/-! A getter returning a method runs before an explicit receiver.
A callable stored as join and a getter for join have different
descriptors and are installed after the closure is allocated. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (Input Call Request)
open Test262.SearchEffects.HookFlow (load load_effect list_effect)

def input : Input → Code V
  | .basic v => ConcatScripts.ConcatFlow.input v
  | .routine body =>
    (Flow.Linear.emit fun h => SearchEffects.register h (.simple body)).bind fun i => .done (.object i)
  | .member getter body =>
    (Flow.Linear.emit fun h => SearchEffects.register h (.simple body)).bind fun i =>
      let d := if getter then Descriptor.accessor (some i) none true true
        else Descriptor.fresh (.object i)
      (Flow.Linear.emit fun t => t.allocate (SearchScripts.plain.put ArrayJoin.joinKey d)).bind
        fun id => .done (.object id)

theorem input_effect (arg h) : effect (input arg) h = Input.eval h arg := by
  cases arg with
  | basic v => exact ConcatScripts.ConcatFlow.input_effect _ _
  | routine | member => rfl

def receiver (i : ObjectId) (c : Call) : Code V :=
  match c.explicit with
  | none => .done (.object i)
  | some v => input v

theorem receiver_effect (i c h) : effect (receiver i c) h = c.receiver h i := by
  rw [receiver,Call.receiver]
  cases c.explicit with
  | none => rfl
  | some v => exact input_effect v h

def request (c : Call) : Code Request :=
  (input c.holder).bind fun
  | .object i =>
    (load i c.method.key).bind fun
      | .normal (.object fn) =>
        Flow.Linear.require (fn = c.method.slot) <|
        (receiver i c).bind fun self =>
        (Flow.Events.compile input c.args).bind fun args => .done ⟨self,args⟩
      | _ => .blocked "array method lookup"
  | _ => .blocked "non-object holder"

theorem request_effect (c h) : effect (request c) h = c.request h := by
  rw [request,Call.request]
  apply receiving (input_effect c.holder h)
  intro holder ready
  cases holder with
  | object i =>
    apply receiving (load_effect i c.method.key ready)
    intro out t
    rcases out with (_|fn|_)|_|_ <;> try rfl
    dsimp only
    rw [Flow.Linear.require_eq]
    cases (guard (fn = c.method.slot) : Option Unit) with
    | none => rfl
    | some _ =>
      apply receiving (receiver_effect i c t)
      intro self u
      apply receiving (list_effect input_effect c.args u)
      intros
      rfl
  | _ => rfl

def call (c : Call) : ResultCode V :=
  (request c).bind fun r => builtin r.receiver r.args c.method

theorem call_effect (c h) : effect (call c) h = c.eval h := by
  rw [call,Call.eval]
  apply receiving (request_effect c h)
  exact fun r t => builtin_effect r.receiver r.args c.method t

theorem called {c out} : Runs machine (call c) h out t ↔ JoinScripts.Invoked h c (out,t) := by
  rw [Flow.Linear.runs_iff,call_effect,JoinScripts.call_iff]

end JsProof.JSCert.Registered.ArrayJoinVM
