import Test262RangeRead

/-! A successful observation follows an actual method lookup. Argument
expressions and assertion arguments are evaluated left to right. Indexed
reads can invoke effectful getters in the same heap as the next step. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RangeScripts
open Objects ArrayRange

def evalInput (h : Realm) : Input → Option (V × Realm)
  | .basic (.read base property) => do
    let (.object i,t) ← SearchEffects.evalTerm h base | none
    load t i (← property.eval (SearchEffects.project t))
  | v => v.eval h

def Call.receiver (h : Realm) (i : ObjectId) (c : Call) : Option (V × Realm) :=
  match c.explicit with
  | some v => evalInput h v
  | none => some (.object i,h)

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← evalInput h c.holder | none
  let (.normal (.object actual),t) ← SearchEffects.getProperty ready i (key c.method) | none
  guard (actual = slot c.method)
  let (receiver,u) ← c.receiver t i
  let (args,final) ← SearchEffects.evalList evalInput u c.args
  return (⟨c.method,receiver,args⟩,final)

def budget : Nat := 256

def Call.eval (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => ArrayRange.invoke ops t r budget

def normal (h : Realm) (call : Call) : Option (V × Realm) := do
  let (.normal v,t) ← call.eval h | none
  return (v,t)

def defineGetter (h : Realm) (i : ObjectId) (k : Key) (body : SearchEffects.Program)
    (config : Option Bool) : Option Realm := do
  let o ← h.node i
  let old := o.own k
  guard ((old.map Descriptor.configurable).getD o.extensible)
  let (desc,t) ← SearchEffects.Member.eval h old config (.getter (.simple body))
  let after ← SearchEffects.updated o k desc (ArrayScripts.isArray (SearchEffects.project t) i)
  return t.setNode i after

theorem define_from_term (h : Realm) (base : Term) (k : Key) (body : SearchEffects.Program)
    (config : Option Bool) (i : ObjectId) (t : Realm)
    (hit : SearchEffects.evalTerm h base = some (.object i,t)) :
    SearchEffects.define h ⟨base,k,.getter (.simple body),config⟩ = defineGetter t i k body config := by
  unfold SearchEffects.define
  dsimp only
  rw [hit]
  rfl

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .input v => evalInput h v
  | .invoke c => normal h c
  | .instanceOf c kind => do
    let (v,t) ← normal h c
    return (ArrayCallback.boolean (← kind.test t v),t)
  | .typeMethod m => do
    let (.object fn,t) ← load h ArrayScripts.arrayProto (key m) | none
    guard (fn = slot m)
    return (CallbackScripts.stringValue (CallbackScripts.typeName t (.object fn)),t)
  | .own neg id k => do
    let .object i ← SearchEffects.lookup h id | none
    let o ← h.node i
    return (ArrayCallback.boolean (if neg then (o.own k).isNone else (o.own k).isSome),h)
  | .member id k => do
    let .object i ← SearchEffects.lookup h id | none
    let hit ← search h i k h.nodes.length
    return (ArrayCallback.boolean hit.isSome,h)
  | .defined arg k body config => do
    let (.object i,t) ← evalInput h arg | none
    return (.object i,← defineGetter t i k body config)
  | .frozen arg => do
    let (.object i,t) ← evalInput h arg | none
    return (.object i,← EditScripts.restrictObject t i true)
  | .arrayBrand id => EditScripts.Expr.eval h (.brand id)

def compare (h : Realm) (a b : Expr) (predicate : V → V → Bool) : Option Realm := do
  let (x,first) ← a.eval h
  let (y,after) ← b.eval first
  if predicate x y then some after else none

def observe (h : Realm) (a b : Expr) : Option Realm := do
  let (.object i,t) ← a.eval h | none
  let (.object j,u) ← b.eval t | none
  Compare.check u i j budget

def Binding.allowed (h : Realm) (id : String) : Binding → Bool
  | .declare => true
  | .lexical => (SearchEffects.lookup h id).isNone
  | .update => (SearchEffects.lookup h id).isSome

def step (h : Realm) : Statement → Option Realm
  | .setup s => CallbackScripts.step [] h s
  | .write base property value => do
    let (.object i,t) ← SearchEffects.evalTerm h base | none
    let k ← property.eval (SearchEffects.project t)
    let (v,u) ← evalInput t value
    SearchEffects.write u i k v
  | .borrow id m => EditScripts.install h id ArrayScripts.arrayProto (key m) (key m) (slot m)
  | .borrowObject m =>
    EditScripts.installAt h ArrayScripts.objectProto ArrayScripts.arrayProto (key m) (key m) (slot m)
  | .install arg k body config => (Expr.eval h (.defined arg k body config)).map Prod.snd
  | .remove base property => do
    let (.object i,t) ← SearchEffects.evalTerm h base | none
    SearchEffects.remove t i (← property.eval (SearchEffects.project t))
  | .bind kind id expr => do
    guard (kind.allowed h id)
    let (v,t) ← expr.eval h
    return SearchEffects.bindName t id v
  | .skip c => (normal h c).map Prod.snd
  | .same neg a b => compare h a b (ArrayScripts.same neg)
  | .strict a b => compare h a b ArrayScripts.strict
  | .matches a b => observe h a b
  | .truth expr => do
    let (.primitive (.flag true),t) ← expr.eval h | none
    return t
  | .throws e call => do
    let (result,t) ← call.eval h
    if SearchEffects.matchesError t e result then some t else none

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind fun next => execute next ss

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

def check (withCompare : Bool) (ss : List Statement) : Bool :=
  admitted withCompare ss && (execute initial ss).isSome

end JsProof.Test262.RangeScripts
