import Test262JoinRead
import Test262NumberText

/-! Method lookup, argument evaluation, the built-in algorithm, and
both operands of each assertion run in sequence on the same heap.
Unsupported getter bodies or failed argument expressions are refused. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.JoinScripts
open Objects Values

def Input.eval (h : Realm) : Input → Option (V × Realm)
  | .basic v => ConcatScripts.evalInput h v
  | .routine body =>
    let (i,t) := SearchEffects.register h (.simple body)
    some (.object i,t)
  | .member getter body =>
    let (i,t) := SearchEffects.register h (.simple body)
    let d := if getter then Descriptor.accessor (some i) none true true
      else Descriptor.fresh (.object i)
    let (id,u) := t.allocate (SearchScripts.plain.put ArrayJoin.joinKey d)
    some (.object id,u)

structure Request where
  receiver : V
  args : List V

def Call.receiver (h : Realm) (i : ObjectId) (c : Call) : Option (V × Realm) :=
  match c.explicit with
  | some v => v.eval h
  | none => some (.object i,h)

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← c.holder.eval h | none
  let (.normal (.object actual),t) ← SearchEffects.getProperty ready i c.method.key | none
  guard (actual = c.method.slot)
  let (receiver,u) ← c.receiver t i
  let (args,final) ← SearchEffects.evalList Input.eval u c.args
  return (⟨receiver,args⟩,final)

def Call.eval (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => invoke NumberText.render t r.receiver r.args c.method

def normal (h : Realm) (call : Call) : Option (V × Realm) := do
  let (.normal v,t) ← call.eval h | none
  return (v,t)

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .input v => v.eval h
  | .invoke c => normal h c
  | .prototype m => do
    let (.object i,t) ← RangeScripts.load h ArrayScripts.arrayProto m.key | none
    guard (i = m.slot)
    RangeScripts.load t i ConcatScripts.prototypeKey

def place (h : Realm) (x : Term) : Option (ObjectId × Realm) :=
  ConcatScripts.Place.eval h (.base x)

def compare (h : Realm) (a b : Expr) (predicate : V → V → Bool) : Option Realm := do
  let (x,first) ← a.eval h
  let (y,after) ← b.eval first
  if predicate x y then some after else none

def step (h : Realm) : Statement → Option Realm
  | .bind fresh id expr => do
    guard (fresh || (SearchEffects.lookup h id).isSome)
    let (v,t) ← expr.eval h
    return SearchEffects.bindName t id v
  | .borrow base method => do
    let (i,t) ← place h base
    EditScripts.installAt t i ArrayScripts.arrayProto method.key method.key method.slot
  | .write base property value => do
    let (i,t) ← place h base
    let k ← property.eval (SearchEffects.project t)
    let (v,u) ← value.eval t
    SearchEffects.write u i k v
  | .remove base property => do
    let (i,t) ← place h base
    SearchEffects.remove t i (← property.eval (SearchEffects.project t))
  | .accessor base k body config => do
    let (i,t) ← place h base
    RangeScripts.defineGetter t i k body config
  | .skip c => (normal h c).map Prod.snd
  | .same neg a b => compare h a b (ArrayScripts.same neg)
  | .strict a b => compare h a b ArrayScripts.strict
  | .throws e call => do
    let (result,t) ← call.eval h
    if SearchEffects.matchesError t e result then some t else none

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: ss => (step h s).bind fun next => execute next ss

def asserts : Statement → Bool
  | .same .. | .strict .. | .throws .. => true
  | _ => false

def Expr.relevant : Expr → Bool
  | .invoke _ | .prototype _ => true
  | .input _ => false

def relevant : Statement → Bool
  | .bind _ _ e => e.relevant
  | .same _ a b | .strict a b => a.relevant || b.relevant
  | .skip _ | .throws .. => true
  | _ => false

def admitted (ss : List Statement) : Bool := ss.any relevant && ss.any asserts

def check (ss : List Statement) : Bool := admitted ss && (execute initial ss).isSome

end JsProof.Test262.JoinScripts
