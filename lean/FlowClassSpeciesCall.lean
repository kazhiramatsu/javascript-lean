import FlowClassSpeciesPrefix

/-! Read the receiver before the mapper expression. Direct calls
    require the array brand. Borrowed methods need only their receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

def operand (i : ObjectId) : Option Initializer → Code (ObjectId × Option V)
  | none => .done (i,none)
  | some expr => (input expr).bind fun x => .done (i,some x)

def request (c : Call) : Code (ObjectId × Option V) :=
  .read fun h => fetch (c.receiver.resolve h) fun i =>
    if !c.borrowed then
      (brand i).bind fun
      | .normal true => .write h (operand i c.mapper)
      | _ => .blocked "invalid array method receiver"
    else operand i c.mapper

def pair (r : ObjectId × Option V × Realm) := ((r.1,r.2.1),r.2.2)

theorem request_effect (c h) :
    effect (request c) h = (Call.input h c).map pair := by
  rw [request,effect,Flow.Linear.lookup,Call.input]
  cases c.receiver.resolve h with
  | none => rfl
  | some i =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    have readMapper (expr : Initializer) :
        effect (operand i (some expr)) h =
          ((expr.eval h).bind fun x => some (i,some x.1,x.2)).map pair := by
      rw [operand,sequence,input_effect]
      cases expr.eval h <;> rfl
    cases c.borrowed with
    | true =>
      cases c.mapper with
      | none => rfl
      | some expr => exact readMapper expr
    | false =>
      rw [Bool.not_false,ite_eq_left rfl,ite_eq_left rfl,sequence,brand_effect]
      cases isArray h i with
      | none => rfl
      | some p =>
        obtain ⟨result,t⟩ := p
        cases result with
        | normal b =>
          cases b with
          | false => rfl
          | true =>
            cases c.mapper with
            | none => rfl
            | some expr => exact readMapper expr
        | _ => rfl

def run (i : ObjectId) (cb : Option V) : Method → ResultCode V
  | .map => fetch cb fun f => loop i .map f
  | .filter => fetch cb fun f => loop i .filter f
  | .flat => insist cb.isNone (flatten i none)
  | .flatMap => insist cb.isSome (flatten i cb)

theorem run_effect (i cb m h) :
    effect (run i cb m) h = SpeciesScripts.apply h i cb m := by
  cases m with
  | map =>
    cases cb with
    | none => rfl
    | some f => exact loop_effect i .map f h
  | filter =>
    cases cb with
    | none => rfl
    | some f => exact loop_effect i .filter f h
  | flat =>
    cases cb with
    | none => exact Flow.Linear.effect_of_implements (flatten_iff i none) h
    | some => rfl
  | flatMap =>
    cases cb with
    | none => rfl
    | some f => exact Flow.Linear.effect_of_implements (flatten_iff i (some f)) h

def call (c : Call) : ResultCode V :=
  (request c).bind fun arg => run arg.1 arg.2 c.method

theorem call_effect (c h) : effect (call c) h = c.run h := by
  rw [call,sequence,request_effect,Call.run]
  cases c.input h with
  | none => rfl
  | some p =>
    obtain ⟨i,fn,t⟩ := p
    exact run_effect i fn c.method t

theorem called {c h out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (call c) h)
      (Flow.VM.start (.done out) t) ↔ Called h c (out,t) := by
  rw [Flow.Linear.trace_iff,call_effect,call_iff]

end JsProof.Test262.SpeciesScripts.SpeciesFlow
