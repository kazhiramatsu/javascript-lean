import Test262EditRead

/-! Evaluation preserves the holder lookup, optional explicit receiver,
ordered argument effects, copied segment and resulting receiver state.
A thrown error can be observed and followed by more assertions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.EditScripts
open Objects ArrayUpdate

def tagKey := Key.string (Assignments.ascii "getClass")

def installAt (h : Realm) (i : ObjectId) (owner : ObjectId) (source destination : Key)
    (fn : ObjectId) : Option Realm := do
  let (.normal (.object actual),t) ← SearchEffects.getProperty h owner source | none
  guard (actual = fn)
  SearchEffects.write t i destination (.object actual)

def install (h : Realm) (id : String) (owner : ObjectId) (source destination : Key)
    (fn : ObjectId) : Option Realm := do
  let .object i ← SearchEffects.lookup h id | none
  installAt h i owner source destination fn

def Call.receiver (h : Realm) (i : ObjectId) (c : Call) : Option (V × Realm) :=
  match c.explicit with
  | some v => v.eval h
  | none => some (.object i,h)

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← c.holder.eval h | none
  let (.normal (.object actual),t) ← SearchEffects.getProperty ready i (key c.method) | none
  guard (actual = slot c.method)
  let (receiver,u) ← c.receiver t i
  let (args,final) ← SearchEffects.evalList SearchEffects.Input.eval u c.args
  return (⟨c.method,receiver,args⟩,final)

def budget : Nat := 256

def Call.eval (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => ArrayUpdate.invoke ops t r budget

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .input v => v.eval h
  | .typeName arg => do
    let (v,t) ← arg.eval h
    return (CallbackScripts.stringValue (CallbackScripts.typeName t v),t)
  | .invoke call => do
    let (.normal result,t) ← call.eval h | none
    return (result,t)
  | .own id k => do
    let .object i ← SearchEffects.lookup h id | none
    let o ← h.node i
    return (ArrayCallback.boolean (o.own k).isSome,h)
  | .absent id k => do
    let .object i ← SearchEffects.lookup h id | none
    let o ← h.node i
    return (ArrayCallback.boolean (o.own k).isNone,h)
  | .tag id => do
    let .object i ← SearchEffects.lookup h id | none
    let (.normal (.object fn),t) ← SearchEffects.getProperty h i tagKey | none
    guard (fn = ArrayScripts.objectString)
    return (CallbackScripts.stringValue
      ("[object " ++ CallbackScripts.tag t (.object i) ++ "]"),t)
  | .brand id => do
    let v ← SearchEffects.lookup h id
    let flag := match v with
      | .object i => ArrayScripts.isArray (SearchEffects.project h) i
      | _ => false
    return (ArrayCallback.boolean flag,h)
  | .concat x y z => some (.primitive (.text (x ++ y ++ z)),h)

def compare (h : Realm) (a b : Expr) (predicate : V → V → Bool) : Option Realm := do
  let (x,first) ← a.eval h
  let (y,after) ← b.eval first
  if predicate x y then some after else none

def step (h : Realm) : Statement → Option Realm
  | .setup s => CallbackScripts.step [] h s
  | .borrow id m => install h id ArrayScripts.arrayProto (key m) (key m) (slot m)
  | .borrowObject m => installAt h ArrayScripts.objectProto ArrayScripts.arrayProto (key m) (key m) (slot m)
  | .remove id property => do
    let .object i ← SearchEffects.lookup h id | none
    SearchEffects.remove h i (← property.eval (SearchEffects.project h))
  | .fixed k v => do
    let o ← h.node ArrayScripts.arrayProto
    guard (o.own k).isNone
    SearchEffects.define h ⟨.builtin .arrayProto,k,.data v,some true⟩
  | .installTag id =>
    install h id ArrayScripts.objectProto Conversion.toStringKey tagKey ArrayScripts.objectString
  | .restrictObject id freeze => do
    let .object i ← SearchEffects.lookup h id | none
    restrictObject h i freeze
  | .lock id => do
    let .object i ← SearchEffects.lookup h id | none
    lockLength h i
  | .bind fresh name expr => do
    guard (fresh || (SearchEffects.lookup h name).isSome)
    let (v,t) ← expr.eval h
    return SearchEffects.bindName t name v
  | .skip call => do
    let (.normal _,t) ← call.eval h | none
    return t
  | .same neg a b => compare h a b (ArrayScripts.same neg)
  | .strict a b .. => compare h a b ArrayScripts.strict
  | .truth expr => do
    let (.primitive (.flag true),t) ← expr.eval h | none
    return t
  | .throws e call => do
    let (result,t) ← call.eval h
    if SearchEffects.matchesError t e result then some t else none

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind fun next => execute next ss

def asserts : Statement → Bool
  | .same .. | .truth .. | .strict .. | .throws .. => true
  | _ => false

def Expr.invokes : Expr → Bool
  | .invoke _ => true
  | _ => false

def invokes : Statement → Bool
  | .bind _ _ e | .truth e => e.invokes
  | .same _ a b | .strict a b .. => a.invokes || b.invokes
  | .skip _ | .throws .. => true
  | _ => false

def check (ss : List Statement) : Bool :=
  ss.any invokes && ss.any asserts && (execute initial ss).isSome

end JsProof.Test262.EditScripts
