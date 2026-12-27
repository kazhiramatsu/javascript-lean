import Test262FrameInputs
import Test262FrameScan

/-! Source statements are run from a fresh realm independently in
each Script mode. Even a successful ordinary method call only counts
when every assertion and every subsequent statement completes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000

namespace JsProof.Test262.FrameScripts
open Objects ArrayCallback

abbrev lexAll := FrameScan.lexAll

def Expr.eval (strict : Bool) (fns : Table) (h : Realm) : Expr → Option (V × Realm)
  | .input item => item.eval h
  | .call c => do
    let (.normal value,t) ← c.eval strict fns h | none
    return (value,t)
  | .instanceOf item p => do
    let (x,t) ← item.eval h
    return (boolean (← FrameScripts.instanceOf t p x),t)

def write (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option Realm := do
  guard (initial.nodes.length ≤ i)
  if k = Assign.lengthKey ∧ ArrayScripts.isArray (project h) i then
    let .primitive (.number _) := v | none
    pure ()
  let t ← SearchScripts.write (project h) i k v
  return merge h t

def step (strict : Bool) (functions : Table) (h : Realm) : Statement → Option Realm
  | .declaration .. | .constructor => some h
  | .bind fresh name expr => do
    guard (fresh || (lookup h name).isSome)
    let (v,next) ← expr.eval strict functions h
    return bindName next name v
  | .uninitialized name =>
    if (lookup h name).isSome then some h else some (bindName h name .undef)
  | .write receiver property expr => do
    let (.object i,next) ← receiver.eval h | none
    let k ← property.eval (project next)
    let (v,ready) ← expr.eval strict functions next
    write ready i k v
  | .skip c => do
    let (.normal _,t) ← c.eval strict functions h | none
    return t
  | .same neg left right => do
    let (x,next) ← left.eval strict functions h
    let (y,after) ← right.eval strict functions next
    if ArrayScripts.same neg x y then some after else none
  | .truth expr => do
    let (.primitive (.flag true),t) ← expr.eval strict functions h | none
    return t

def execute (strict : Bool) (functions : Table) (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step strict functions h s).bind (fun next => execute strict functions next ss)

def run (strict : Bool) (ss : List Statement) : Option Realm :=
  (hoist ss).bind fun (table,h) => execute strict table h ss

def asserts : Statement → Bool
  | .same .. | .truth .. => true
  | _ => false

def Expr.methodCall : Expr → Bool
  | .call _ => true
  | _ => false

def usesCallback : Statement → Bool
  | .bind _ _ e | .write _ _ e | .truth e => e.methodCall
  | .same _ a b => a.methodCall || b.methodCall
  | .skip _ => true
  | _ => false

def admitted (ss : List Statement) : Bool := ss.any usesCallback && ss.any asserts
def inMode (strict : Bool) (ss : List Statement) : Bool := admitted ss && (run strict ss).isSome
def check (ss : List Statement) : Bool := inMode false ss && inMode true ss

end JsProof.Test262.FrameScripts
