import FlowProperty

/-!
An expression can yield a reference until its enclosing operation
performs GetValue. Assignment uses the original reference exactly once.
A call reads its target before its arguments and tests callability after
evaluating them. Only direct member references contribute a receiver.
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

def force (m : Module) (p : Action Operand) : Action Val :=
  Act.bind p (Operand.get m)

def rvalue (p : Action Val) : Action Operand :=
  Act.bind p fun v => Act.pure (.value v)

def combine (op : Binary) (x : Val) (rhs : Action Val) : Action Val :=
  match shortCircuit op x with
  | some false => Act.pure x
  | some true => rhs
  | none => Act.bind rhs fun y => Act.lift "binary conversion" (primitiveBinary op x y)

def assignment (m : Module) (ref : Operand) (rhs : Action Val) : Action Val :=
  match ref with
  | .value _ => .blocked "invalid left-hand side"
  | .ref target => Act.bind rhs (Act.write m target)

def callTarget (m : Module) (target : Operand) (args : Action (List Val)) : Action Val :=
  Act.bind (Operand.get m target) fun fn =>
    Act.bind args fun vs => Act.invoke fn target.receiver vs

mutual
  def evaluate (m : Module) : Expr → Action Operand
    | .lit v => Act.pure (.value v)
    | .self => .read fun s => Act.pure (.value s.receiver)
    | .ident x => Act.pure (.ref (.localVar x))
    | .typeOf e =>
      Act.bind (force m (evaluate m e)) fun x => Act.pure (.value (Module.typeOf m x))
    | .unary op e =>
      Act.bind (force m (evaluate m e)) fun x =>
        rvalue (Act.lift "unary conversion" (unary op x))
    | .binary op a b =>
      Act.bind (force m (evaluate m a)) fun x =>
        rvalue (combine op x (force m (evaluate m b)))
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
    | .call fn xs =>
      Act.bind (evaluate m fn) fun target => rvalue (callTarget m target (arguments m xs))
    | .record fields =>
      Act.bind Act.allocate fun id =>
        Act.bind (members m id fields) fun _ => Act.pure (.value (.object id))
  termination_by structural e => e

  def arguments (m : Module) : List Expr → Action (List Val)
    | [] => Act.pure []
    | x :: xs =>
      Act.bind (force m (evaluate m x)) fun v =>
        Act.bind (arguments m xs) fun vs => Act.pure (v :: vs)
  termination_by structural xs => xs

  def members (m : Module) (id : Nat) : List (Key × Expr) → Action Unit
    | [] => Act.pure ()
    | (k,e) :: xs =>
      Act.bind (force m (evaluate m e)) fun v =>
        Act.bind (Act.defineField id k v) fun _ => members m id xs
  termination_by structural xs => xs
end

def eval (m : Module) (e : Expr) : Action Val := force m (evaluate m e)

end JsProof.Flow
