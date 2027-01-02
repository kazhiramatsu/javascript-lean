import JModelRequestChain
import Test262AsiCall

/-!
A call reads the target before the argument, then looks up its closure
in the resulting heap. The log is updated before parameter writes, and
a returned expression uses the saved environment and the current heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
abbrev Query := Term × Env
abbrev Task := Plan Memory Query V

def ask (e : Term) (env : Env) : Task V := .send (e,env)

def deliver (env : Env) : Option Term → Task V
  | none => .done .undef
  | some e => ask e env

def invoke (v : V) (arg : Option V) : Task V :=
  match v with
  | .object id =>
    .read fun s =>
      match Asi.Call.lookup s id with
      | none => .blocked "missing closure"
      | some f =>
        let env := Asi.Call.bind f.formal (arg.getD .undef) f.env
        match Asi.Call.enter {s with calls := (id,arg)::s.calls} env f.store with
        | none => .blocked "unsupported parameter write"
        | some t => .write t (deliver env f.result)
  | _ => .blocked "expected callable object"

def arguments (env : Env) (f : V) : Option Term → Task V
  | none => invoke f none
  | some e => (ask e env).bind fun v => invoke f (some v)

def instruction (env : Env) : Term → Task V
  | .record x value => (ask value env).bind fun v => .read fun t =>
    let (result,u) := literal t [(key x,v)]
    .write u (.done result)
  | .field base x => (ask base env).bind fun v =>
    .action (fun t => settle t (BinaryScript.getField x v t.heap)) "unsupported field access"
  | .arithmetic mul left right =>
    (ask left env).bind fun a => (ask right env).bind fun b =>
      .action (fun u => settle u (BinaryScript.calculate (if mul then .mul else .add) u.heap a b))
        "unsupported numeric operation"
  | .invoke head arg => (ask head env).bind fun f => arguments env f arg
  | leaf => .action (Asi.Call.next (fun _ _ _ => none) leaf env) "unsupported expression"

def expand : Flow.Expansion Memory Query V := fun q => instruction q.2 q.1
def machine := Flow.plain expand

def answers (exec : Asi.Call.Eval) : RequestLayer.Interpreter Memory Query V :=
  fun q => exec q.1 q.2

theorem asked (exec : Asi.Call.Eval) (env : Env) (e : Term) (s : Memory) :
    RequestLayer.run (answers exec) (ask e env) s = exec e env s :=
  RequestLayer.receive ..

theorem delivered (exec : Asi.Call.Eval) (env : Env) (e : Option Term) (s : Memory) :
    RequestLayer.run (answers exec) (deliver env e) s = Asi.Call.deliver exec env s e := by
  cases e with
  | none => rfl
  | some e => exact asked ..

theorem invoked (exec : Asi.Call.Eval) (arg : Option V) (s : Memory) (v : V) :
    RequestLayer.run (answers exec) (invoke v arg) s = Asi.Call.invoke exec s v arg := by
  cases v with
  | primitive | symbol => rfl
  | object i =>
    rw [invoke,RequestLayer.run,Asi.Call.invoke]
    cases found : Asi.Call.lookup s i with
    | none => rfl
    | some f =>
      dsimp only [Bind.bind,Option.bind]
      cases Asi.Call.enter {s with calls := (i,arg)::s.calls}
          (Asi.Call.bind f.formal (arg.getD .undef) f.env) f.store with
      | none => rfl
      | some u => exact delivered ..

end JsProof.JSCert.Registered.AsiCall
