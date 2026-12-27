import Test262CallbackRuntime

/-! The callback and optional thisArg or initial value are evaluated once.
Assertions observe the heap after previous invocations and any caught
exceptions, with no reset between statements in the same Script. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Objects Values ArrayCallback

def arguments (m : Method) (receiver : V) : List V → Request
  | [] => ⟨m,receiver,.undef,none⟩
  | callback :: xs => ⟨m,receiver,callback,xs.head?⟩

def Call.receiver (c : Call) (i : ObjectId) (h : Realm) : Option (V × Realm) :=
  match c.explicit with
  | none => some (.object i,h)
  | some expr => expr.eval h

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← c.holder.eval h | none
  guard (ArrayScripts.isArray (SearchEffects.project ready) i)
  let (receiver,t) ← c.receiver i ready
  let (vs,next) ← SearchEffects.evalList SearchEffects.Input.eval t c.args
  return (arguments c.method receiver vs,next)

def Call.eval (functions : Table) (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => invoke (ops functions) t r SearchScripts.budget

def Expr.eval (functions : Table) (h : Realm) : Expr → Option (V × Realm)
  | .input v => v.eval h
  | .call c => do
    let (.normal v,t) ← c.eval functions h | none
    return (v,t)
  | .hasOwn base key => do
    let (.object i,t) ← SearchEffects.evalTerm h base | none
    let o ← t.node i
    let k ← key.eval (SearchEffects.project t)
    return (boolean (o.own k).isSome,t)

def step (functions : Table) (h : Realm) : Statement → Option Realm
  | .declaration .. => some h
  | .bind fresh name expr => do
    guard (fresh || (SearchEffects.lookup h name).isSome)
    let (v,next) ← expr.eval functions h
    return SearchEffects.bindName next name v
  | .uninitialized name =>
    if (SearchEffects.lookup h name).isSome then some h else some (SearchEffects.bindName h name .undef)
  | .write receiver property expr => do
    let (.object i,next) ← SearchEffects.evalTerm h receiver | none
    let k ← property.eval (SearchEffects.project next)
    let (v,ready) ← expr.eval functions next
    SearchEffects.write ready i k v
  | .define property => SearchEffects.define h property
  | .setPrototype name => SearchEffects.setPrototype h name
  | .setMethod base kind program => SearchEffects.setMethod h base kind program
  | .skip c => do
    let (.normal _,t) ← c.eval functions h | none
    return t
  | .same neg left right => do
    let (x,next) ← left.eval functions h
    let (y,after) ← right.eval functions next
    if ArrayScripts.same neg x y then some after else none
  | .truth expr => do
    let (.primitive (.flag true),t) ← expr.eval functions h | none
    return t
  | .throws e c => do
    let (result,t) ← c.eval functions h
    if SearchEffects.matchesError t e result then some t else none

def execute (functions : Table) (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step functions h s).bind (fun next => execute functions next ss)

def run (ss : List Statement) : Option Realm :=
  (hoist ss).bind fun (table,h) => execute table h ss

def asserts : Statement → Bool
  | .same .. | .truth .. | .throws .. => true
  | _ => false

def Expr.methodCall : Expr → Bool
  | .call _ => true
  | _ => false

def usesCallback : Statement → Bool
  | .bind _ _ e | .write _ _ e | .truth e => e.methodCall
  | .same _ a b => a.methodCall || b.methodCall
  | .skip _ | .throws .. => true
  | _ => false

def check (ss : List Statement) : Bool :=
  ss.any usesCallback && ss.any asserts && (run ss).isSome

end JsProof.Test262.CallbackScripts
