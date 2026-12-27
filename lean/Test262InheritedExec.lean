import Test262InheritedRealm

/-! Method lookup happens before evaluation of any arguments. The call
receives f even though its method lives on Array.prototype. Assertions
observe the state left behind by the call. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.InheritedScripts
open Objects ArrayCallback CallbackScripts

def resolve (h : Realm) (m : Method) : Option ObjectId := do
  let .object i ← SearchEffects.lookup h "f" | none
  if i ≠ ArrayScripts.arrayProto ∧ brand h (.object i) = some (.normal false) ∧
     search h i (key m) h.nodes.length = some (some (methodSlot m)) then
    some i
  else none

def Dispatch.request (h : Realm) (d : Dispatch) : Option (Request × Realm) := do
  let id ← resolve h d.method
  let (args,t) ← SearchEffects.evalList SearchEffects.Input.eval h d.args
  return (arguments d.method (.object id) args,t)

def Dispatch.eval (functions : Table) (h : Realm) (d : Dispatch) :
    Option (Outcome CallbackScripts.State V) :=
  (d.request h).bind fun (req,t) => invoke (CallbackScripts.ops functions) t req SearchScripts.budget

def Observe.accept (functions : Table) (observation : Observe) :
    Outcome CallbackScripts.State V → Option Realm
  | (result,t) =>
    match observation,result with
    | .drop,.normal _ => some t
    | .bind id,.normal v => some (SearchEffects.bindName t id v)
    | .truth,.normal (.primitive (.flag true)) => some t
    | .same neg expected,.normal x => do
      let (y,after) ← expected.eval functions t
      if ArrayScripts.same neg x y then some after else none
    | .throws fault,_ => if SearchEffects.matchesError t fault result then some t else none
    | _,_ => none

def step (functions : Table) (h : Realm) : Command → Option Realm
  | .plain s => CallbackScripts.step functions h s
  | .method d => (d.eval functions h).bind (d.result.accept functions)
  | .brand id expected => do
    let v ← SearchEffects.lookup h id
    if brand h v = some (.normal expected) then some h else none

def run (functions : Table) (h : Realm) : List Command → Option Realm
  | [] => some h
  | s :: ss => (step functions h s).bind fun next => run functions next ss

def execute (p : Program) := (bootstrap p).bind fun (functions,h) => run functions h p.items

def check (p : Program) : Bool :=
  p.items.any called && p.items.any tested && (execute p).isSome

end JsProof.Test262.InheritedScripts
