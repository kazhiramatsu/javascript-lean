import FlowProxyReflect
import FlowOrdinaryFunction
import FlowDelete
import FlowSuperCall
import FlowConversionCall

/-!
An expression can yield a reference until its enclosing operation
performs GetValue. Assignment uses the original reference exactly once.
A call reads its target before its arguments and tests callability after
evaluating them. Member and super references contribute a receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

inductive Operand where
  | value (v : Val)
  | ref (r : Reference)
  deriving Repr, DecidableEq

def Operand.receiver : Operand → Val
  | .ref r => r.receiver
  | .value _ => .undef

def Operand.get (m : Module) : Operand → Action Val
  | .value v => Act.pure v
  | .ref r => Act.read m r

def Operand.delete (m : Module) : Operand → Action Val
  | .value _ => Act.pure (flag true)
  | .ref (.member base raw) => Act.deleteMember m base raw
  | .ref (.localVar _) => .blocked "unqualified delete"
  | .ref (.fixed _) => Act.stop .typeError
  | .ref (.inherited ..) => Act.stop .referenceError
  | .ref (.hidden ..) => .blocked "delete of a private reference"

/-- The method home is immutable. Evaluate the key with the receiver
already captured. Resolve the base in the heap *after* key evaluation.
Leave raw key conversion to GetValue or PutValue. -/
def superRef (index : Action Val) : Action Operand :=
  .read fun s =>
    match Env.current s with
    | none => .blocked "dangling this binding"
    | some (.error e) => Act.stop e
    | some (.ok self) =>
      match Env.find "super." s.frames with
      | some ⟨_,.direct (.object home),false⟩ =>
        Act.bind index fun raw =>
          .read fun t =>
            match t.heap.node home with
            | none => .blocked "missing method home"
            | some o => Act.pure (.ref (.inherited
                (Objects.Prototypes.encode o.prototype) raw self))
      | _ => .blocked "missing super binding"

def force (m : Module) (p : Action Operand) : Action Val :=
  Act.bind p (Operand.get m)

def rvalue (p : Action Val) : Action Operand :=
  Act.bind p fun v => Act.pure (.value v)

def combine (m : Module) (op : Binary) (x : Val) (rhs : Action Val) : Action Val :=
  match shortCircuit op x with
  | some false => Act.pure x
  | some true => rhs
  | none => Act.bind rhs fun y => SourceConversion.binaryOp m op x y

def assignment (m : Module) (ref : Operand) (rhs : Action Val) : Action Val :=
  match ref with
  | .value _ => .blocked "invalid left-hand side"
  | .ref target => Act.bind rhs (Act.write m target)

/-- A logical assignment can skip both the right operand and PutValue.
An arithmetic assignment obtains the left value before starting the RHS. -/
def replaceValue (m : Module) (r : Reference) (op : Binary) (x : Val)
    (rhs : Action Val) : Action Val :=
  match shortCircuit op x with
  | some false => Act.pure x
  | some true => Act.bind rhs (Act.write m r)
  | none =>
    Act.bind rhs fun y =>
      Act.bind (SourceConversion.binaryOp m op x y) (Act.write m r)

/-- GetValue retains the converted [[ReferencedName]] for PutValue.
Only a read-modify-write operation needs to carry the revised reference.
The nullish-base test precedes any user conversion. -/
def pin (m : Module) (ref : Reference) : Action Reference :=
  match ref with
  | .member base (.object j) =>
    if nullish base then Act.stop .typeError
    else Act.bind (Act.toKey m (.object j)) fun k =>
      Act.pure (.member base (keyValue k))
  | .inherited base (.object j) receiver =>
    if nullish base then Act.stop .typeError
    else Act.bind (Act.toKey m (.object j)) fun k =>
      Act.pure (.inherited base (keyValue k) receiver)
  | _ => Act.pure ref

def compound (m : Module) (ref : Operand) (op : Binary) (rhs : Action Val) : Action Val :=
  match ref with
  | .value _ => .blocked "invalid compound assignment target"
  | .ref raw => Act.bind (pin m raw) fun r =>
    Act.bind (Act.read m r) fun x => replaceValue m r op x rhs

def update (m : Module) (ref : Operand) (increment returnOld : Bool) : Action Val :=
  match ref with
  | .value _ => .blocked "invalid update target"
  | .ref raw => Act.bind (pin m raw) fun r =>
    Act.bind (Act.read m r) fun x =>
      Act.bind (SourceConversion.numberOf m x) fun old =>
        Act.bind (Act.lift "update arithmetic" (incremented increment old)) fun new =>
          Act.bind (Act.write m r new) fun _ =>
            Act.pure (if returnOld then old else new)

def callTarget (m : Module) (target : Operand) (args : Action (List Val)) : Action Val :=
  Act.bind (Operand.get m target) fun fn =>
    Act.bind args fun vs => Act.invoke fn target.receiver vs

/-- A shadowing binding receives an ordinary property lookup with the
original receiver before the arguments are evaluated. -/
def objectCall (m : Module) (method : ObjectMethod) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s "Object" with
    | none => Act.bind args (Act.intrinsicCall m method)
    | some none => Act.stop .referenceError
    | some (some v) => callTarget m (.ref (.member v (keyValue method.property))) args

/-- Capture the binding (or its method) before evaluating arguments.
The intrinsic continuation sees the entire list after evaluation. -/
def conversionCall (m : Module) (op : ConversionCall) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s op.base with
    | none => Act.bind args (ConversionCall.invoke m op)
    | some none => Act.stop .referenceError
    | some (some v) =>
      match op.method with
      | none => callTarget m (.value v) args
      | some k => callTarget m (.ref (.member v (keyValue k))) args

def reflectCall (m : Module) (method : ReflectMethod) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s "Reflect" with
    | none => Act.bind args (Proxy.reflect m method)
    | some none => Act.stop .referenceError
    | some (some v) => callTarget m (.ref (.member v (keyValue method.property))) args

def proxyCall (m : Module) (use : ProxyUse) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s "Proxy" with
    | none =>
      Act.bind args fun vs => match use with
        | .call => Act.stop .typeError
        | .create => Proxy.create m false vs
        | .revocable => Proxy.create m true vs
    | some none => Act.stop .referenceError
    | some (some v) => match use with
      | .call => callTarget m (.value v) args
      | .create => Act.bind args (Construction.direct m v)
      | .revocable => callTarget m (.ref (.member v (keyValue (key "revocable")))) args

def reflectApply (m : Module) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s "Reflect" with
    | none => Act.bind args (Forward.reflect m)
    | some none => Act.stop .referenceError
    | some (some v) => callTarget m (.ref (.member v (keyValue (key "apply")))) args

def reflectConstruct (m : Module) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s "Reflect" with
    | none => Act.bind args (Construction.reflect m)
    | some none => Act.stop .referenceError
    | some (some v) => callTarget m (.ref (.member v (keyValue (key "construct")))) args

def checkArray (m : Module) (args : Action (List Val)) : Action Val :=
  .read fun s =>
    match Module.reference m s "Array" with
    | none => Act.bind args fun vs => .read fun t =>
      match vs.headD .undef with
      | .object i => Act.bind (Proxy.array t.heap i) fun yes => Act.pure (flag yes)
      | _ => Act.pure (flag false)
    | some none => Act.stop .referenceError
    | some (some v) => callTarget m (.ref (.member v (keyValue (key "isArray")))) args

/-- A computed property key becomes available before evaluating the field.
Only a syntactically anonymous definition receives the name. Well-known
symbols use their description surrounded by brackets. -/
def fieldValue (home : Nat) (k : Key) (e : Expr) (ordinary : Action Val) : Action Val :=
  match e with
  | .arrow params body none =>
    Closure.create params body (Closure.propertyName k)
  | .function none params body none =>
    Closure.function none params body (Closure.propertyName k)
  | .method kind ps body => Closure.createMethod home k kind ps body
  | _ => ordinary

def installField (id : Nat) (k : Key) (e : Expr) (v : Val) : Action Unit :=
  match e with
  | .method kind .. => Act.defineMethod id k kind v
  | _ => Act.defineField id k v

/-- GetValue runs once, before a computed key or any argument. A
nullish guard returns from the whole suffix. Keeping the original
operand supplies this even when an argument replaces the callee. -/
def chainStep (m : Module) (base : Operand) (guarded : Bool)
    (perform : Val → Action Operand) (rest : Operand → Action Operand) : Action Operand :=
  Act.bind (base.get m) fun v =>
    if guarded && nullish v then Act.pure (.value .undef)
    else Act.bind (perform v) rest

mutual
  def evaluate (m : Module) : Expr → Action Operand
    | .lit v => Act.pure (.value v)
    | .arrow params body name => rvalue (Closure.create params body name)
    | .function binding ps body name => rvalue (Closure.function binding ps body name)
    | .method .. => .blocked "method outside object literal"
    | .privateName _ | .staticBlock _ => .blocked "misplaced class element"
    | .privateGet base name =>
      Act.bind (force m (evaluate m base)) fun v =>
        Act.bind (Brand.owner name) fun id => Act.pure (.ref (.hidden v id name))
    | .instanceOf lhs rhs =>
      Act.bind (force m (evaluate m lhs)) fun subject =>
      Act.bind (force m (evaluate m rhs)) fun ctor => rvalue (Instance.test subject ctor)
    | .fixed w => Act.bind (Instance.fixed m w) fun ref => Act.pure (.ref ref)
    | .hasKey lhs rhs =>
      Act.bind (force m (evaluate m lhs)) fun raw =>
      Act.bind (force m (evaluate m rhs)) fun
        | .object i => rvalue (Act.bind (Act.toKey m raw) (Proxy.has m i))
        | _ => Act.stop .typeError
    | .privateIn name rhs =>
      Act.bind (force m (evaluate m rhs)) fun v =>
        Act.bind (Brand.owner name) fun id => rvalue (Brand.has v id name)
    | .nextBinding name update => .read fun s =>
      match Env.advance name s with
      | none => .blocked "missing loop binding"
      | some t => .write t (evaluate m update)
    | .self => rvalue Act.thisValue
    | .superCall xs => rvalue (Heritage.callSuper m (arguments m xs))
    | .classDef inner p ctor fields display =>
      rvalue (Heritage.define m inner display ctor (classParent m p) (classKeys m fields))
    | .newTarget => rvalue Act.newTarget
    | .superGet k => superRef (force m (evaluate m k))
    | .ident x => Act.pure (.ref (.localVar x))
    | .delete e =>
      Act.bind (evaluate m e) fun operand => rvalue (operand.delete m)
    | .typeOf e =>
      Act.bind (force m (evaluate m e)) fun x =>
        .read fun t => Act.pure (.value (Module.typeOf m t.heap x))
    | .unary op e =>
      Act.bind (force m (evaluate m e)) fun x =>
        rvalue (SourceConversion.unaryOp m op x)
    | .binary op a b =>
      Act.bind (force m (evaluate m a)) fun x =>
        rvalue (combine m op x (force m (evaluate m b)))
    | .comma a b =>
      Act.bind (force m (evaluate m a)) fun _ =>
        rvalue (force m (evaluate m b))
    | .choose test yes no =>
      Act.bind (force m (evaluate m test)) fun x =>
        rvalue (force m (if truth x then evaluate m yes else evaluate m no))
    | .get base k =>
      Act.bind (force m (evaluate m base)) fun v =>
        Act.pure (.ref (.member v (keyValue k)))
    | .index base index =>
      Act.bind (force m (evaluate m base)) fun v =>
        Act.bind (force m (evaluate m index)) fun k =>
          Act.pure (.ref (.member v k))
    | .assign lhs rhs =>
      Act.bind (evaluate m lhs) fun ref =>
        rvalue (assignment m ref (force m (evaluate m rhs)))
    | .modify op lhs rhs =>
      Act.bind (evaluate m lhs) fun ref =>
        rvalue (compound m ref op (force m (evaluate m rhs)))
    | .update increment returnOld lhs =>
      Act.bind (evaluate m lhs) fun ref => rvalue (update m ref increment returnOld)
    | .chain base links =>
      Act.bind (evaluate m base) fun initial => chainLinks m initial links
    | .call fn xs =>
      Act.bind (evaluate m fn) fun target => rvalue (callTarget m target (arguments m xs))
    | .construct fn xs =>
      Act.bind (force m (evaluate m fn)) fun target =>
        rvalue (Act.bind (arguments m xs) (Construction.direct m target))
    | .objectCall method xs => rvalue (objectCall m method (arguments m xs))
    | .proxy use xs => rvalue (proxyCall m use (arguments m xs))
    | .reflect method xs => rvalue (reflectCall m method (arguments m xs))
    | .reflectApply xs => rvalue (reflectApply m (arguments m xs))
    | .reflectConstruct xs => rvalue (reflectConstruct m (arguments m xs))
    | .isArrayCall xs => rvalue (checkArray m (arguments m xs))
    | .conversionCall op xs => rvalue (conversionCall m op (arguments m xs))
    | .array items =>
      Act.bind (ArrayStore.allocate m 0) fun id =>
        Act.bind (elements m id 0 items) fun _ => Act.pure (.value (.object id))
    | .record fields =>
      Act.bind Act.allocate fun id =>
        Act.bind (members m id fields) fun _ => Act.pure (.value (.object id))
  termination_by structural e => e

  def chainLinks (m : Module) (base : Operand) : List ChainLink → Action Operand
    | [] => Act.pure base
    | link :: tail =>
      chainStep m base link.guarded (chainAction m base.receiver link)
        (fun next => chainLinks m next tail)
  termination_by structural links => links

  def chainAction (m : Module) (self : Val) : ChainLink → Val → Action Operand
    | .get _ k, v => Act.pure (.ref (.member v (keyValue k)))
    | .index _ index, v =>
      Act.bind (force m (evaluate m index)) fun k => Act.pure (.ref (.member v k))
    | .privateGet _ name, v =>
      Act.bind (Brand.owner name) fun id => Act.pure (.ref (.hidden v id name))
    | .call _ args, fn =>
      rvalue (Act.bind (arguments m args) fun vs => Act.invoke fn self vs)
  termination_by structural link _ => link

  def classParent (m : Module) : Option Expr → Option (Action Val)
    | none => none
    | some e => some (force m (evaluate m e))
  termination_by structural p => p

  def classKeys (m : Module) : List (Bool × Expr × Expr) → List Heritage.Member
    | [] => []
    | (side,name,e) :: xs => (side,Heritage.nameOf name e (force m (evaluate m name)),e) :: classKeys m xs
  termination_by structural xs => xs

  def arguments (m : Module) : List Expr → Action (List Val)
    | [] => Act.pure []
    | x :: xs =>
      Act.bind (force m (evaluate m x)) fun v =>
        Act.bind (arguments m xs) fun vs => Act.pure (v :: vs)
  termination_by structural xs => xs

  def elements (m : Module) (id pos : Nat) : List (Option Expr) → Action Unit
    | [] => ArrayStore.size id pos
    | none :: tail => elements m id (pos+1) tail
    | some e :: tail =>
      Act.bind (force m (evaluate m e)) fun v =>
        Act.bind (ArrayStore.create id pos v) fun _ => elements m id (pos+1) tail
  termination_by structural xs => xs

  def fieldExpr (m : Module) (id : Nat) (k : Key) (ordinary : Action Val) :
      Expr → Action Val
    | .classDef none p ctor fields none =>
      Heritage.define m none (Closure.displayName .plain k) ctor (classParent m p) (classKeys m fields)
    | e => fieldValue id k e ordinary
  termination_by structural e => e

  def members (m : Module) (id : Nat) : List (Option Expr × Expr) → Action Unit
    | [] => Act.pure ()
    | (none,e) :: xs =>
      Act.bind (force m (evaluate m e)) fun v =>
        Act.bind (Act.installProto m id v) fun _ => members m id xs
    | (some name,e) :: xs =>
      Act.bind (force m (evaluate m name)) fun raw =>
        Act.bind (Act.toKey m raw) fun k =>
          Act.bind (fieldExpr m id k (force m (evaluate m e)) e) fun v =>
            Act.bind (installField id k e v) fun _ => members m id xs
  termination_by structural xs => xs
end

def eval (m : Module) (e : Expr) : Action Val := force m (evaluate m e)

end JsProof.Flow
