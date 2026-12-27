import Test262SearchEffectsOps

/-! Ordered invocation and whole-script execution. Arguments must
complete normally. An assertion can only catch the error that actually
escaped its search, including changes made by earlier conversion calls. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SearchEffects
open Objects Values ArraySearch

def Call.receiver (c : Call) (i : ObjectId) (h : Realm) : Option (V × Realm) :=
  match c.explicit with
  | none => some (.object i,h)
  | some expr => expr.eval h

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← c.holder.eval h | none
  guard (ArrayScripts.isArray (project ready) i)
  let (receiver,t) ← c.receiver i ready
  let (vs,next) ← evalList Input.eval t c.args
  return (SearchScripts.arguments c.method receiver vs,next)

def Call.eval (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => invoke ops t r SearchScripts.budget

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .input v => v.eval h
  | .search c => do
    let (.normal v,t) ← c.eval h | none
    return (v,t)

def step (h : Realm) : Statement → Option Realm
  | .bind fresh name expr => do
    guard (fresh || (lookup h name).isSome)
    let (v,next) ← expr.eval h
    return bindName next name v
  | .uninitialized name =>
    if (lookup h name).isSome then some h else some (bindName h name .undef)
  | .write receiver property expr => do
    let (.object i,next) ← evalTerm h receiver | none
    let k ← property.eval (project next)
    let (v,ready) ← expr.eval next
    write ready i k v
  | .define property => define h property
  | .setPrototype name => setPrototype h name
  | .setMethod base kind program => setMethod h base kind program
  | .skip c => do
    let (.normal _,t) ← c.eval h | none
    return t
  | .same neg left right => do
    let (x,next) ← left.eval h
    let (y,after) ← right.eval next
    if ArrayScripts.same neg x y then some after else none
  | .truth expr => do
    let (.primitive (.flag true),t) ← expr.eval h | none
    return t
  | .throws e c => do
    let (result,t) ← c.eval h
    if matchesError t e result then some t else none

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind (fun next => execute next ss)

def asserts : Statement → Bool
  | .same .. | .truth .. | .throws .. => true
  | _ => false

def Expr.methodCall : Expr → Bool
  | .search _ => true
  | _ => false

def usesSearch : Statement → Bool
  | .bind _ _ e | .write _ _ e | .truth e => e.methodCall
  | .same _ a b => a.methodCall || b.methodCall
  | .skip _ | .throws .. => true
  | _ => false

def Item.supplies : Item → Bool
  | .methods _ => true
  | _ => false

def Input.supplies : Input → Bool
  | .basic _ => false
  | .item a => a.supplies
  | .record fields => fields.any (fun entry => entry.2.supplies)
  | .construct items => items.any Item.supplies

def Call.supplies (c : Call) : Bool :=
  c.holder.supplies || c.explicit.any Input.supplies || c.args.any Input.supplies

def Expr.supplies : Expr → Bool
  | .input v => v.supplies
  | .search c => c.supplies

def usesEffects : Statement → Bool
  | .define _ | .setPrototype _ | .setMethod .. => true
  | .bind _ _ e | .write _ _ e | .truth e => e.supplies
  | .same _ a b => a.supplies || b.supplies
  | .skip c | .throws _ c => c.supplies
  | _ => false

def check (ss : List Statement) : Bool :=
  ss.any usesEffects && ss.any usesSearch && ss.any asserts && (execute initial ss).isSome

end JsProof.Test262.SearchEffects
