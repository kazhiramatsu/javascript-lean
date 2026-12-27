import Test262CallbackValue

/-! Declaration instantiation happens before the first statement. Names
of callbacks cannot be reassigned. Captured locals are looked up in the
current heap on each invocation. Assignment to formals is outside this
profile. Property effects may target a formal's object. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Objects Values ArrayCallback

structure Binding where
  name : String
  id : ObjectId
  code : Callback

abbrev Table := List Binding

def routine (length : Nat) : Object :=
  {prototype := some ArrayScripts.functionProto,
   properties := [(Assign.lengthKey,.data (indexValue length) false false true)]}

def register (functions : Table) (h : Realm) (name : String) (code : Callback) :
    Option (Table × Realm) := do
  guard (!(functions.any fun b => b.name == name))
  let (id,t) := h.allocate (routine code.params.length)
  return (⟨name,id,code⟩ :: functions,SearchEffects.bindName t name (.object id))

def instantiate (functions : Table) (h : Realm) : List Statement → Option (Table × Realm)
  | [] => some (functions,h)
  | .declaration name code :: ss => do
    let (table,t) ← register functions h name code
    instantiate table t ss
  | _ :: ss => instantiate functions h ss

def hoist (ss : List Statement) := instantiate [] SearchEffects.initial ss

def Frame.outer (f : Frame) (h : Realm) (id : String) : Bool :=
  !(f.params.contains id) && (SearchEffects.lookup h id).isSome

def Action.eval (f : Frame) (h : Realm) : Action → Option Realm
  | .assign id formula => do
    guard (f.outer h id)
    let (v,t) ← formula.eval f h
    return SearchEffects.bindName t id v
  | .increment id => do
    guard (f.outer h id)
    let (.normal (),t) ← SearchEffects.Action.run h (.increment id) | none
    return t
  | .write id key formula => do
    let (target,k) ← f.reference h id key
    let (v,t) ← formula.eval f h
    SearchEffects.write t target k v
  | .remove id key => do
    let (target,k) ← f.reference h id key
    SearchEffects.remove h target k

def effects (f : Frame) (h : Realm) : List Action → Option Realm
  | [] => some h
  | a :: rest => (a.eval f h).bind fun next => effects f next rest

def Return.eval (f : Frame) (h : Realm) : Return → Option (Outcome State V)
  | .empty => some (.normal .undef,h)
  | .fail kind => some (SearchEffects.raised h kind)
  | .value expr => do
    let (v,t) ← expr.eval f h
    return (.normal v,t)

-- A nested body can complete normally and continue. Even an explicit
-- return of undefined stops later statements. Failure of the partial
-- evaluator remains separate from every JavaScript completion.
abbrev Flow := Option (Objects.Completion V)

def Body.eval (f : Frame) (h : Realm) : Body → Option (Flow × Realm)
  | .actions items => (effects f h items).map fun t => (none,t)
  | .finish result => (result.eval f h).map fun (value,t) => (some value,t)
  | .branch test yes no => do
    let (value,t) ← test.eval f h
    if truth value then yes.eval f t else no.eval f t
  | .seq first rest => do
    let (flow,t) ← first.eval f h
    match flow with
    | none => rest.eval f t
    | some value => return (some value,t)

def Callback.run (h : Realm) (id : ObjectId) (call : Invocation) (body : Callback) :
    Option (Outcome State V) :=
  let f : Frame := ⟨body.params,call⟩
  (body.body.eval f (SearchEffects.note h id call.thisArg)).map
    fun (flow,t) => (flow.getD (.normal .undef),t)

def lookupCode (functions : Table) (id : ObjectId) : Option Callback :=
  (functions.find? (fun b => b.id == id)).map Binding.code

def callable (functions : Table) (h : Realm) : V → Bool
  | .object id => (lookupCode functions id).isSome || (SearchEffects.findBody h id).isSome
  | _ => false

def invokeCallback (functions : Table) (h : Realm) (call : Invocation) : Option (Outcome State V) := do
  let .object id := call.callback | none
  if let some code := lookupCode functions id then return ← code.run h id call
  -- The only other first-class function admitted as an argument is
  -- function() {}. All other closure references stay private to getters.
  let some (.simple ⟨[],.normal (.scalar (.constant .undef))⟩) :=
    SearchEffects.findBody h id | none
  return (.normal .undef,SearchEffects.note h id call.thisArg)

-- Every admitted input array has the pristine constructor and species.
-- A non-array receiver also uses the default ArrayCreate branch.
def allocate (h : Realm) (_ : ObjectId) (len : Nat) : Option (Outcome State ObjectId) :=
  if len ≤ Arrays.maxLength then
    let o := Arrays.build (some ArrayScripts.arrayProto) len []
    let (_,t) := ArrayScripts.allocate (SearchEffects.project h) o
    some (.normal h.nodes.length,SearchEffects.merge h t)
  else some (SearchEffects.raised h .rangeError)

def create (h : Realm) (id : ObjectId) (n : Nat) (v : V) : Option (Outcome State Unit) := do
  guard (ArrayScripts.isArray (SearchEffects.project h) id)
  let o ← h.node id
  let k := Assign.indexKey n
  guard (o.extensible && (o.own k).isNone)
  let after ← SearchEffects.updated o k (.fresh v) true
  return (.normal (),h.setNode id after)

-- Punctuation outside the ASCII StringNumericLiteral alphabet (for
-- example a numeric separator) makes the entire conversion NaN.
def allowed (u : Nat) : Bool :=
  decide (128 ≤ u ∨ (48 ≤ u ∧ u ≤ 57) ∨ (65 ≤ u ∧ u ≤ 90) ∨ (97 ≤ u ∧ u ≤ 122)) ||
    [9,10,11,12,13,32,43,45,46].contains u

def offset (h : Realm) (v : V) : Option (Outcome State ArraySearch.Offset) :=
  match v with
  | .primitive (.text s) =>
    if s.all allowed then SearchEffects.convert h v else some (.normal (.natural 0),h)
  | _ => SearchEffects.convert h v

def ops (functions : Table) : Ops State where
  base := {SearchEffects.ops with convert := offset}
  callable := callable functions
  invoke := invokeCallback functions
  allocate := allocate
  create := create

end JsProof.Test262.CallbackScripts
