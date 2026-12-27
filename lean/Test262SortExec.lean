import Test262SortRead

/-! Expressions cannot create additional sort closures. Accessors and
comparators can be registered only by explicit top-level statements.
The same table and current heap are used for the entire invocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SortScripts
open Objects Values ArraySort

def budget := 256

def evalInput (env : Context) (h : Realm) : Input → Option (V × Realm)
  | .read base property => do
    let (.object i,t) ← SearchEffects.evalTerm h base | none
    let (.normal v,u) ← get env t i (← property.eval (SearchEffects.project t)) | none
    return (v,u)
  | v => SearchEffects.lifted h (v.eval (SearchEffects.project h))

def Call.receiver (env : Context) (h : Realm) (i : ObjectId) (c : Call) : Option (V × Realm) :=
  match c.explicit with
  | some v => evalInput env h v
  | none => some (.object i,h)

def Call.request (env : Context) (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← evalInput env h c.holder | none
  let (.normal (.object actual),t) ← get env ready i (key c.method) | none
  guard (actual = slot c.method)
  let (receiver,u) ← c.receiver env t i
  let (args,final) ← SearchEffects.evalList (evalInput env) u c.args
  return (⟨c.method,receiver,args.head?.getD .undef⟩,final)

def resolvedOps (env : Context) := ops NumberText.render env

def Call.eval (env : Context) (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request env h).bind fun (r,t) => ArraySort.invoke (resolvedOps env) t r budget

def normal (env : Context) (h : Realm) (c : Call) : Option (V × Realm) := do
  let (.normal v,t) ← c.eval env h | none
  return (v,t)

def Expr.eval (env : Context) (h : Realm) : Expr → Option (V × Realm)
  | .input v => evalInput env h v
  | .invoke c => normal env h c
  | .instanceOf c kind => do
    let (v,t) ← normal env h c
    return (ArrayCallback.boolean (← kind.test t v),t)
  | .own id k => do
    let .object i ← SearchEffects.lookup h id | none
    let o ← h.node i
    return (ArrayCallback.boolean (o.own k).isSome,h)
  | .member id k => do
    let .object i ← SearchEffects.lookup h id | none
    let hit ← search h i k h.nodes.length
    return (ArrayCallback.boolean hit.isSome,h)
  | .frozen arg => do
    let (.object i,t) ← evalInput env h arg | none
    return (.object i,← EditScripts.restrictObject t i true)

def compare (env : Context) (h : Realm) (a b : Expr) (predicate : V → V → Bool) : Option Realm := do
  let (x,first) ← a.eval env h
  let (y,after) ← b.eval env first
  if predicate x y then some after else none

def observe (env : Context) (h : Realm) (a b : Expr) : Option Realm := do
  let (.object i,t) ← a.eval env h | none
  let (.object j,u) ← b.eval env t | none
  RangeScripts.Compare.check u i j budget

def invokeSetup (h : Realm) (base : Term) : Option (ObjectId × Realm) := do
  let (.object i,t) ← SearchEffects.evalTerm h base | none
  return (i,t)

def bindHook (w : World) (base : Term) (k : Key) (hook : Hook) : Option World := do
  let (i,t) ← invokeSetup w.heap base
  guard (ArrayScripts.isArray (SearchEffects.project t) i || SearchEffects.ordinary t i ||
    i == ArrayScripts.objectProto)
  let o ← t.node i
  let old := o.own k
  guard ((old.map Descriptor.configurable).getD o.extensible)
  let (g,u) := register ⟨w.table,t⟩ (.getter hook.before hook.result) 0
  let (s,ready) := match hook.after with
    | none => (SearchEffects.previousSetter old,u)
    | some (actions,e) =>
      let (id,next) := register u (.setter actions e) 1
      (some id,next)
  let d := Descriptor.accessor (some g) s (old.any Descriptor.enumerable)
    (old.any Descriptor.configurable)
  let fresh ← SearchEffects.updated o k d (ArrayScripts.isArray (SearchEffects.project t) i)
  return {ready with heap := ready.heap.setNode i fresh}

def bindComparator (w : World) (id : String) (direction : Option Bool) : Option World := do
  guard (SearchEffects.lookup w.heap id).isNone
  let body := match direction with
    | some descending => Closure.difference descending
    | none => .ties
  let (fn,t) := register w body 2
  return {t with heap := SearchEffects.bindName t.heap id (.object fn)}

def Binding.allowed (h : Realm) (id : String) : Binding → Bool
  | .declare => true
  | .fixed => (SearchEffects.lookup h id).isNone
  | .update => (SearchEffects.lookup h id).isSome

def numberValue : V → Bool
  | .primitive (.number _) => true
  | _ => false

def ordinaryStep (env : Context) (h : Realm) : Statement → Option Realm
  | .comparator .. | .accessor .. => none
  | .write base property value => do
    let (i,t) ← invokeSetup h base
    let k ← property.eval (SearchEffects.project t)
    let (v,u) ← evalInput env t value
    if k = Assign.lengthKey ∧ ArrayScripts.isArray (SearchEffects.project u) i then
      guard (numberValue v)
    putData u i k v
  | .borrow base m => do
    let (i,t) ← invokeSetup h base
    EditScripts.installAt t i ArrayScripts.arrayProto (key m) (key m) (slot m)
  | .remove base property => do
    let (i,t) ← invokeSetup h base
    SearchEffects.remove t i (← property.eval (SearchEffects.project t))
  | .bind kind id expr => do
    guard (kind.allowed h id)
    let (v,t) ← expr.eval env h
    return SearchEffects.bindName t id v
  | .skip c => (normal env h c).map Prod.snd
  | .same neg a b => compare env h a b (ArrayScripts.same neg)
  | .strict a b => compare env h a b ArrayScripts.strict
  | .matches a b => observe env h a b
  | .truth expr => do
    let (.primitive (.flag true),t) ← expr.eval env h | none
    return t
  | .throws e call => do
    let (result,t) ← call.eval env h
    if SearchEffects.matchesError t e result then some t else none

def step (w : World) : Statement → Option World
  | .comparator id desc => bindComparator w id desc
  | .accessor base k hook => bindHook w base k hook
  | s => (ordinaryStep w.table w.heap s).map fun h => ⟨w.table,h⟩

def execute (w : World) : List Statement → Option World
  | [] => some w
  | s :: ss => (step w s).bind fun next => execute next ss

def usesComparison : Statement → Bool
  | .matches .. => true
  | _ => false

def asserts : Statement → Bool
  | .same .. | .truth .. | .strict .. | .matches .. | .throws .. => true
  | _ => false

def Expr.invokes : Expr → Bool
  | .invoke _ | .instanceOf .. => true
  | _ => false

def invokes : Statement → Bool
  | .bind _ _ e | .truth e => e.invokes
  | .same _ a b | .strict a b | .matches a b => a.invokes || b.invokes
  | .skip _ | .throws .. => true
  | _ => false

def admitted (withCompare : Bool) (ss : List Statement) : Bool :=
  ss.any invokes && ss.any asserts && (ss.any usesComparison == withCompare)

def start : World := ⟨[],initial⟩

def check (withCompare : Bool) (ss : List Statement) : Bool :=
  admitted withCompare ss && (execute start ss).isSome

end JsProof.Test262.SortScripts
