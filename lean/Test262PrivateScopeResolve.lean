import Test262PrivateScopeSyntax

/-!
ECMA-262 (2025), 9.2 and 15.7.14. Each class evaluation allocates a
fresh private environment containing all declared names before any method
is installed. The constructor identity serves as the scope identity in
this closed fragment. The lexical search never inspects the receiver.

A field holding a closed constant function is represented by its callable
ID, allocated during initialization. This profile permits only calls on
that kind of binding. In particular, the read-only method assignment rule
cannot discharge a check about a writable field containing a function.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

structure Scope where
  owner : ObjectId
  entries : List Entry
  deriving Repr

structure Binding where
  owner : ObjectId
  callOnly : Bool
  deriving Repr, DecidableEq

def Scope.binding (scope : Scope) (label : String) : Binding :=
  ⟨scope.owner,scope.entries.any fun e => e.name == label && match e.code with
    | .hidden (.callable _) => true
    | _ => false⟩

def resolve (label : String) : List Scope → Option Binding
  | [] => none
  | frame :: outer =>
    if declares frame.entries label then some (frame.binding label)
    else resolve label outer

inductive Resolves (label : String) : List Scope → Binding → Prop
  | here : declares s.entries label = true → Resolves label (s :: outer) (s.binding label)
  | outside : declares s.entries label = false → Resolves label outer b →
      Resolves label (s :: outer) b

theorem resolves_iff {name env b} : resolve name env = some b ↔ Resolves name env b := by
  constructor
  · induction env with
    | nil => intro ok; cases ok
    | cons level rest ih =>
      rw [resolve]
      cases decl : declares level.entries name with
      | true => intro ok; cases ok; exact .here decl
      | false => intro ok; exact .outside decl (ih ok)
  · intro proof
    induction proof with
    | here yes => rw [resolve,yes]; rfl
    | outside no _ ih => rw [resolve,no]; exact ih

theorem shadowed (inner outer : Scope) (rest : List Scope) {name}
    (decl : declares inner.entries name = true) (distinct : inner.owner ≠ outer.owner)
    {b} (found : Resolves name (inner :: outer :: rest) b) :
    b.owner = inner.owner ∧ b.owner ≠ outer.owner := by
  have ok := resolves_iff.mpr found
  rw [resolve,decl] at ok
  cases ok
  exact ⟨rfl,distinct⟩

theorem inherited_name (inner : Scope) (outer : List Scope) {label b}
    (absent : declares inner.entries label = false) :
    Resolves label (inner :: outer) b ↔ Resolves label outer b := by
  rw [← resolves_iff,← resolves_iff,resolve,absent]
  rfl

-- A local function called as an identifier has undefined dynamic this
-- in class code. Its receiver comes from the immutable captured binding.
structure Context where
  directThis : Option ObjectId
  lexicalThis : Option ObjectId
  localBinding : Option ObjectId

def Capture.enter (self : ObjectId) : Capture → Context
  | .direct => ⟨some self,none,none⟩
  | .arrow => ⟨none,some self,none⟩
  | .binding => ⟨none,none,some self⟩

def Capture.base (self : ObjectId) (mode : Capture) : Option ObjectId :=
  let ctx := mode.enter self
  match mode with
  | .direct => ctx.directThis
  | .arrow => ctx.lexicalThis
  | .binding => ctx.localBinding

theorem Capture.base_eq (self mode) : Capture.base self mode = some self := by
  cases mode <;> rfl

def arg : Nat → List Objects.Value → Objects.Value
  | _, [] => .undef
  | 0, v :: _ => v
  | n+1, _ :: rest => arg n rest

inductive Operation where
  | read | call | write (v : Datum)
  deriving Repr, DecidableEq

def RHS.eval (args : List Objects.Value) : RHS → Option Datum
  | .value v => some v
  | .argument i => do
    let .primitive d := arg i args | none
    return d

def Op.eval (args : List Objects.Value) : Op → Option Operation
  | .read => some .read
  | .call => some .call
  | .write v => (v.eval args).map Operation.write

def Target.receiver (capture : Capture) (self : ObjectId) (args : List Objects.Value) :
    Target → Option ObjectId
  | .self => capture.base self
  | .argument i => do
    let .object id := arg i args | none
    return id

structure Closure where
  env : List Scope
  body : Access
  deriving Repr

structure Request where
  address : Address
  op : Operation
  returns : Bool
  deriving Repr

def Closure.prepare (c : Closure) (self : ObjectId) (args : List Objects.Value) : Option Request := do
  let b ← resolve c.body.label c.env
  let id ← c.body.target.receiver c.body.capture self args
  let op ← c.body.op.eval args
  if !b.callOnly || op == .call then
    return ⟨⟨id,b.owner,c.body.label⟩,op,c.body.returns⟩
  else none

inductive Prepared (c : Closure) (self : ObjectId) (args : List Objects.Value) : Request → Prop
  | make : Resolves c.body.label c.env b →
      c.body.target.receiver c.body.capture self args = some receiverId →
      c.body.op.eval args = some op →
      (!b.callOnly || op == .call) = true →
      Prepared c self args ⟨⟨receiverId,b.owner,c.body.label⟩,op,c.body.returns⟩

theorem prepared {c : Closure} {self args req} (ok : c.prepare self args = some req) :
    Prepared c self args req := by
  rw [Closure.prepare] at ok
  obtain ⟨b,found,ok⟩ := splitBind ok
  obtain ⟨id,base,ok⟩ := splitBind ok
  obtain ⟨op,action,ok⟩ := splitBind ok
  change (if !b.callOnly || op == .call then
    some (Request.mk ⟨id,b.owner,c.body.label⟩ op c.body.returns) else none) = some req at ok
  split at ok
  · rename_i allowed
    cases ok
    exact .make (resolves_iff.mp found) base action allowed
  · cases ok

theorem Prepared.lexical {c self other args values first second}
    (a : Prepared c self args first) (b : Prepared c other values second) :
    first.address.owner = second.address.owner := by
  cases a with
  | make left =>
    cases b with
    | make right =>
      have same := Option.some.inj ((resolves_iff.mpr left).symm.trans (resolves_iff.mpr right))
      exact congrArg Binding.owner same

theorem Prepared.call_only {c self args req b} (ok : Prepared c self args req)
    (there : Resolves c.body.label c.env b) (restricted : b.callOnly = true) :
    req.op = .call := by
  cases ok with
  | make found _ _ allowed =>
    have same := Option.some.inj ((resolves_iff.mpr found).symm.trans (resolves_iff.mpr there))
    rw [same,restricted] at allowed
    exact beq_iff_eq.mp allowed
theorem Prepared.nearest {c self args req inner outer} (ok : Prepared c self args req)
    (inside : c.env = inner :: outer) (decl : declares inner.entries c.body.label = true) :
    req.address.owner = inner.owner := by
  cases ok with
  | make found =>
    have resolved := resolves_iff.mpr found
    rw [inside,resolve,decl] at resolved
    cases resolved
    rfl

theorem Prepared.receiver {c self args req} (ok : Prepared c self args req)
    (localBase : c.body.target = .self) : req.address.receiver = self := by
  cases ok with
  | make _ base =>
    rw [localBase,Target.receiver,Capture.base_eq] at base
    cases base
    rfl
end JsProof.Test262.Classes.PrivateScope
