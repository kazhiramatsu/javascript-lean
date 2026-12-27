import Test262ClassFreshMethod

/-!
Resolution is lexical. The base for the subsequent private lookup may
instead come from the receiver, an argument or a captured outer object.
There is no retry on an enclosing declaration if the selected slot is
missing, is getter-only, is setter-only, or is a read-only method.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

def atArg : Nat → List V → Option V
  | 0,v :: _ => some v
  | n+1,_ :: vs => atArg n vs
  | _,[] => none

def objectArg (i : Nat) (args : List V) : Option ObjectId := do
  let .object id ← atArg i args | none
  return id

def RHS.eval (args : List V) : RHS → Option Datum
  | .value d => some d
  | .parameter i => do
    let .primitive d ← atArg i args | none
    return d

def Target.eval (receiver : ObjectId) (capture : Option ObjectId) (args : List V) :
    Target → Option ObjectId
  | .receiver => some receiver
  | .captured => capture
  | .argument i => objectArg i args

inductive Instruction where
  | read
  | write (d : Datum)
  | invoke
  | rebind (receiver : ObjectId)
  deriving Repr

def Operation.eval (args : List V) : Operation → Option Instruction
  | .read => some .read
  | .write rhs => do return .write (← rhs.eval args)
  | .invoke none => some .invoke
  | .invoke (some i) => do return .rebind (← objectArg i args)

structure Request where
  address : Address
  instruction : Instruction
  deriving Repr

def Access.prepare (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V) :
    Option Request := do
  let binding ← PrivateScope.resolve a.label ctx.env
  let target ← a.base.eval receiver ctx.captured args
  let inst ← a.op.eval args
  return ⟨⟨target,binding.owner,a.label⟩,inst⟩

def Prepared (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V)
    (r : Request) : Prop :=
  ∃ b, PrivateScope.Resolves a.label ctx.env b ∧ r.address.owner = b.owner ∧
    r.address.label = a.label ∧ a.base.eval receiver ctx.captured args = some r.address.receiver ∧
    a.op.eval args = some r.instruction

theorem prepared {a ctx receiver args r}
    (ok : Access.prepare a ctx receiver args = some r) : Prepared a ctx receiver args r := by
  rw [Access.prepare] at ok
  obtain ⟨b,declared,ok⟩ := splitBind ok
  obtain ⟨id,base,ok⟩ := splitBind ok
  obtain ⟨op,inst,ok⟩ := splitBind ok
  cases ok
  exact ⟨b,PrivateScope.resolves_iff.mp declared,rfl,rfl,base,inst⟩

theorem Prepared.nearest {a ctx receiver args r inner outer rest}
    (ok : Prepared a ctx receiver args r) (scope : ctx.env = inner::outer::rest)
    (present : PrivateScope.declares inner.entries a.label = true)
    (different : inner.owner ≠ outer.owner) :
    r.address.owner = inner.owner ∧ r.address.owner ≠ outer.owner := by
  obtain ⟨b,found,owner,_⟩ := ok
  rw [scope] at found
  rw [owner]
  exact PrivateScope.shadowed _ _ _ present different found

theorem Prepared.captured {a ctx receiver args r id}
    (ok : Prepared a ctx receiver args r) (base : a.base = .captured)
    (saved : ctx.captured = some id) : r.address.receiver = id := by
  obtain ⟨_,_,_,_,resolved,_⟩ := ok
  rw [base,Target.eval,saved] at resolved
  exact (Option.some.inj resolved).symm

theorem Prepared.rebound {a ctx receiver args r}
    (ok : Prepared a ctx receiver args r) (base : a.base = .receiver) :
    r.address.receiver = receiver := by
  obtain ⟨_,_,_,_,resolved,_⟩ := ok
  rw [base,Target.eval] at resolved
  exact (Option.some.inj resolved).symm

def Request.execute (r : Request) (fs : Functions) (h : Store) : Option (Outcome Memory V) :=
  match r.instruction with
  | .read => readPrivate fs h r.address
  | .write d => asValue (privateWrite (applyFn fs) h r.address d)
  | .invoke => asValue (privateCall (applyFn fs) h r.address .undef)
  | .rebind id => invokeBound fs h r.address id

theorem no_fallback {r : Request} {fs h} (absent : findSlot h r.address = none) :
    r.execute fs h = some (.typeError,h) := by
  rw [Request.execute]
  cases r.instruction with
  | read =>
    rw [readPrivate,absent]
    change asValue (privateRead (applyFn fs) h r.address) = _
    rw [(wrong_brand _ _ _ .undef absent).1]
    rfl
  | write v =>
    change asValue (privateWrite (applyFn fs) h r.address v) = _
    rw [(wrong_brand _ _ _ v absent).2.1]
    rfl
  | invoke =>
    change asValue (privateCall (applyFn fs) h r.address .undef) = _
    rw [(wrong_brand _ _ _ .undef absent).2.2]
    rfl
  | rebind obj =>
    change invokeBound fs h r.address obj = _
    rw [invokeBound,absent]

theorem no_getter {a id fs h} (slot : findSlot h a = some (.setter id)) :
    Request.execute ⟨a,.read⟩ fs h = some (.typeError,h) := by
  change readPrivate fs h a = _
  rw [readPrivate,slot]
  change asValue (privateRead (applyFn fs) h a) = _
  rw [privateRead,slot]
  rfl

theorem no_setter {a id fs h} (slot : findSlot h a = some (.getter id)) (v : Datum) :
    Request.execute ⟨a,.write v⟩ fs h = some (.typeError,h) := by
  change asValue (privateWrite (applyFn fs) h a v) = _
  rw [privateWrite,slot]
  rfl

theorem method_immutable {a id fs h} (slot : findSlot h a = some (.method id)) (v : Datum) :
    Request.execute ⟨a,.write v⟩ fs h = some (.typeError,h) := by
  change asValue (privateWrite (applyFn fs) h a v) = _
  rw [privateWrite,slot]
  rfl

def Access.invoke (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V)
    (w : World) : Option (Answer V) := do
  let request ← a.prepare ctx receiver args
  let (status,h) ← request.execute w.functions w.heap
  return (status.map (fun v => if a.returns then v else .undef),{w with heap := h})

def Executed (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V)
    (w : World) (out : Answer V) : Prop :=
  ∃ r status h, Prepared a ctx receiver args r ∧
    r.execute w.functions w.heap = some (status,h) ∧
    out = (status.map (fun v => if a.returns then v else .undef),{w with heap := h})

theorem executed {a ctx receiver args w out}
    (ok : Access.invoke a ctx receiver args w = some out) : Executed a ctx receiver args w out := by
  rw [Access.invoke] at ok
  obtain ⟨r,ready,ok⟩ := splitBind ok
  obtain ⟨⟨status,h⟩,done,ok⟩ := splitBind ok
  cases ok
  exact ⟨r,status,h,prepared ready,done,rfl⟩

theorem brand_error {a ctx receiver args r} {w : World}
    (ready : Access.prepare a ctx receiver args = some r)
    (absent : findSlot w.heap r.address = none) :
    a.invoke ctx receiver args w = some (.typeError,w) := by
  rw [Access.invoke,ready]
  change (r.execute w.functions w.heap >>= fun result =>
    some (result.1.map (fun v => if a.returns then v else .undef),{w with heap := result.2})) = _
  rw [no_fallback absent]
  rfl
end JsProof.Test262.Classes.Fresh
