import Test262SortRealm

/-! A finite closure table interprets the indexed accessors. Captured
names resolve in the current heap. Their effects operate on the named
array. The final field access uses the original receiver. Unsupported
re-entry into another indexed accessor causes refusal. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SortScripts
open Objects Values

def field : Key := .string (Assignments.ascii "foo")

inductive Mutation where
  | put (id : String) (k : Key) (v : Term)
  | remove (id : String) (k : Key)
  | resize (id : String) (shrink : Bool) (n : Nat)
  | push (id : String) (v : Term)
  | pop (id : String)
  deriving Lean.ToExpr

inductive Return where
  | field
  | value (v : Term)
  | fail (e : Fault)
  deriving Lean.ToExpr

inductive Closure where
  | difference (descending : Bool)
  | ties
  | getter (effects : List Mutation) (result : Return)
  | setter (effects : List Mutation) (failure : Option Fault)
  deriving Lean.ToExpr

abbrev Context := List (ObjectId × Closure)

structure World where
  table : Context
  heap : Realm

def resolve : Context → ObjectId → Option Closure
  | [],_ => none
  | (j,b) :: rest,i => if i = j then some b else resolve rest i

def register (w : World) (body : Closure) (arity : Nat) : ObjectId × World :=
  let (id,h) := w.heap.allocate (CallbackScripts.routine arity)
  (id,⟨(id,body) :: w.table,h⟩)

theorem resolves (w : World) (body : Closure) (n : Nat) :
    resolve (register w body n).2.table (register w body n).1 = some body := by
  unfold register
  dsimp only
  rw [resolve,ite_eq_left rfl]

def array (h : Realm) (id : String) : Option ObjectId := do
  let .object i ← SearchEffects.lookup h id | none
  guard (ArrayScripts.isArray (SearchEffects.project h) i)
  return i

def updateEnds (h : Realm) (i : ObjectId) (m : ArrayEnds.Method) (args : List V) :
    Option Realm := do
  let method := ArrayUpdate.Method.ends m
  let (.object fn,t) ← RangeScripts.load h i (EditScripts.key method) | none
  guard (fn = EditScripts.slot method)
  let (.normal _,u) ← ArrayUpdate.invoke EditScripts.ops t ⟨method,.object i,args⟩ 8 | none
  return u

-- Failed body assignments are refused. They need not behave identically
-- in strict and non-strict code. A successful mutation works in either.
def putData (h : Realm) (i : ObjectId) (k : Key) (v : V) : Option Realm := do
  let (.normal (),t) ← EditScripts.put h i k v | none
  return t

def Mutation.apply (h : Realm) : Mutation → Option Realm
  | .put id k x => do
    let i ← array h id
    let (v,t) ← SearchEffects.evalTerm h x
    putData t i k v
  | .remove id k => do SearchEffects.remove h (← array h id) k
  | .resize id shrink n => do
    let i ← array h id
    let o ← h.node i
    let (len,_) ← Arrays.lengthOf o
    guard (!shrink || n ≤ len)
    let size := if shrink then len-n else len+n
    guard (size ≤ Arrays.maxLength)
    putData h i Assign.lengthKey (ArrayCallback.indexValue size)
  | .push id x => do
    let i ← array h id
    let (v,t) ← SearchEffects.evalTerm h x
    updateEnds t i .push [v]
  | .pop id => do updateEnds h (← array h id) .pop []

def mutate (h : Realm) : List Mutation → Option Realm
  | [] => some h
  | op :: tail => (op.apply h).bind fun t => mutate t tail

def readClosure (h : Realm) (i : ObjectId) (effects : List Mutation) (finish : Return) :
    Option (Outcome State V) := do
  let t ← mutate h effects
  match finish with
  | .field => SearchEffects.getProperty t i field
  | .value x => do
    let (v,u) ← SearchEffects.evalTerm t x
    return (.normal v,u)
  | .fail problem => return SearchEffects.raised t problem

def writeClosure (h : Realm) (i : ObjectId) (v : V) (effects : List Mutation)
    (failure : Option Fault) : Option (Outcome State Unit) := do
  let t ← mutate h effects
  match failure with
  | some problem => return SearchEffects.raised t problem
  | none => return (.normal (),← putData t i field v)

theorem getter_field {h t : Realm} {effects : List Mutation} (i : ObjectId)
    (ok : mutate h effects = some t) :
    readClosure h i effects .field = SearchEffects.getProperty t i field := by
  rw [readClosure,ok]; rfl

theorem setter_fail {h t : Realm} {effects : List Mutation} (i : ObjectId) (v : V) (e : Fault)
    (ok : mutate h effects = some t) :
    writeClosure h i v effects (some e) = some (SearchEffects.raised t e) := by
  rw [writeClosure,ok]; rfl

end JsProof.Test262.SortScripts
