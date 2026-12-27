import Test262ConcatRead

/-! Lookup, argument evaluation, species selection, spreading and harness
comparisons share a single heap. Each argument is evaluated exactly once.
Property keys cannot be used to modify the intrinsic Array constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ConcatScripts
open Objects

-- A non-callable null method shadows a callable prototype member.
-- Getter and callback bodies are registered here and run only on demand.
def hooks (h : Realm) (o : Object) : Hooks → V × Realm
  | [] =>
    let (i,t) := h.allocate o
    (.object i,t)
  | (kind,none) :: rest =>
    hooks h (o.put kind.key (.fresh (.primitive .null))) rest
  | (kind,some body) :: rest =>
    let (id,t) := SearchEffects.register h (.simple body)
    hooks t (o.put kind.key (.fresh (.object id))) rest

def Item.eval (h : Realm) : Item → Option (Descriptor × Realm)
  | .term t => (SearchEffects.evalTerm h t).map fun (v,u) => (.fresh v,u)
  | .object methods =>
    let (v,u) := hooks h SearchScripts.plain methods
    some (.fresh v,u)
  | .getter body =>
    let (i,u) := SearchEffects.register h (.simple body)
    some (.accessor (some i) none true true,u)

def fields (h : Realm) (o : Object) : List (Key × Item) → Option (V × Realm)
  | [] => some (hooks h o [])
  | (k,item) :: rest => do
    let (v,t) ← item.eval h
    fields t (o.put k v) rest

def evalInput (h : Realm) : Input → Option (V × Realm)
  | .shared input => RangeScripts.evalInput h input
  | .throwing fault => some (failFunction h fault)
  | .methods entries => some (hooks h SearchScripts.plain entries)
  | .record attrs => fields h SearchScripts.plain attrs

theorem null_method (h : Realm) (o : Object) (kind : SearchEffects.HookName) (more : Hooks) :
    hooks h o ((kind,none) :: more) =
      hooks h (o.put kind.key (.fresh (.primitive .null))) more := rfl

abbrev budget := RangeScripts.budget

structure Request where
  receiver : V
  args : List V

def Call.receiver (h : Realm) (i : ObjectId) (c : Call) : Option (V × Realm) :=
  match c.explicit with
  | some v => evalInput h v
  | none => some (.object i,h)

def Call.request (h : Realm) (c : Call) : Option (Request × Realm) := do
  let (.object i,ready) ← evalInput h c.holder | none
  let (.normal (.object actual),t) ← SearchEffects.getProperty ready i key | none
  guard (actual = slot)
  let (receiver,u) ← c.receiver t i
  let (args,final) ← SearchEffects.evalList evalInput u c.args
  return (⟨receiver,args⟩,final)

def Call.eval (h : Realm) (c : Call) : Option (Outcome State V) :=
  (c.request h).bind fun (r,t) => ArrayConcat.request ops t r.receiver r.args budget

def normal (h : Realm) (call : Call) : Option (V × Realm) := do
  let (.normal v,t) ← call.eval h | none
  return (v,t)

def indexTest (h : Realm) (v : V) (index : Nat) (kind : CallbackScripts.Instance) :
    Option (V × Realm) := do
  let .object i := v | none
  let (item,t) ← RangeScripts.load h i (Assign.indexKey index)
  return (ArrayCallback.boolean (← kind.test t item),t)

def Expr.eval (h : Realm) : Expr → Option (V × Realm)
  | .input v => evalInput h v
  | .invoke c => normal h c
  | .instanceOf c index kind => do
    let (v,t) ← normal h c
    indexTest t v index kind
  | .proto id => do
    let .object i ← SearchEffects.lookup h id | none
    let o ← h.node i
    return (match o.prototype with | none => .primitive .null | some parent => .object parent,h)
  | .own id k => EditScripts.Expr.eval h (.own id k)
  | .tag id => EditScripts.Expr.eval h (.tag id)
  | .brand id => EditScripts.Expr.eval h (.brand id)

def Place.eval (h : Realm) : Place → Option (ObjectId × Realm)
  | .base expression => do
    let (.object i,t) ← SearchEffects.evalTerm h expression | none
    guard (i ≠ ArrayScripts.arrayCtor)
    return (i,t)
  | .ctor name => do
    let .object i ← SearchEffects.lookup h name | none
    let (.object ref,t) ← RangeScripts.load h i ctorKey | none
    guard (ref ≠ ArrayScripts.arrayCtor)
    return (ref,t)

theorem Place.pristine {h t : Realm} {path : Place} {i : ObjectId}
    (ok : path.eval h = some (i,t)) : i ≠ ArrayScripts.arrayCtor := by
  intro eq
  subst i
  cases path with
  | base b =>
    obtain ⟨⟨v,u⟩,_,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object =>
      obtain ⟨_,guarded,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      cases guarded
    | _ => cases rest
  | ctor id =>
    obtain ⟨v,_,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object =>
      obtain ⟨⟨w,u⟩,_,rest⟩ := Assign.bind_some_iff.mp rest
      cases w with
      | object =>
        obtain ⟨_,guarded,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        cases guarded
      | _ => cases rest
    | _ => cases rest

def compare (h : Realm) (a b : Expr) (predicate : V → V → Bool) : Option Realm := do
  let (x,first) ← a.eval h
  let (y,after) ← b.eval first
  if predicate x y then some after else none

def observe (h : Realm) (a b : Expr) : Option Realm := do
  let (.object i,t) ← a.eval h | none
  let (.object j,u) ← b.eval t | none
  RangeScripts.Compare.check u i j budget

def step (h : Realm) : Statement → Option Realm
  | .empty id =>
    if (SearchEffects.lookup h id).isSome then some h else some (SearchEffects.bindName h id .undef)
  | .bind fresh id expr => do
    guard (fresh || (SearchEffects.lookup h id).isSome)
    let (v,t) ← expr.eval h
    return SearchEffects.bindName t id v
  | .borrow base => do
    let (i,t) ← Place.eval h (.base base)
    EditScripts.installAt t i ArrayScripts.arrayProto key key slot
  | .installTag id => EditScripts.step h (.installTag id)
  | .write base property value => do
    let (i,t) ← base.eval h
    let k ← property.eval (SearchEffects.project t)
    let (v,u) ← evalInput t value
    SearchEffects.write u i k v
  | .remove base property => do
    let (i,t) ← base.eval h
    SearchEffects.remove t i (← property.eval (SearchEffects.project t))
  | .accessor base k body config => do
    let (i,t) ← base.eval h
    RangeScripts.defineGetter t i k body config
  | .skip c => (normal h c).map Prod.snd
  | .same neg a b => compare h a b (ArrayScripts.same neg)
  | .strict a b => compare h a b ArrayScripts.strict
  | .matches a b => observe h a b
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
  | .same .. | .strict .. | .matches .. | .throws .. => true
  | _ => false

def Expr.invokes : Expr → Bool
  | .invoke _ | .instanceOf .. => true
  | _ => false

def invokes : Statement → Bool
  | .bind _ _ e => e.invokes
  | .same _ a b | .strict a b | .matches a b => a.invokes || b.invokes
  | .skip _ | .throws .. => true
  | _ => false

def admitted (withCompare : Bool) (ss : List Statement) : Bool :=
  ss.any invokes && ss.any asserts && (ss.any usesComparison == withCompare)

def check (withCompare : Bool) (ss : List Statement) : Bool :=
  admitted withCompare ss && (execute initial ss).isSome

end JsProof.Test262.ConcatScripts
