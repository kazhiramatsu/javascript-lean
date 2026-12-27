import Test262LegacyAccessorsEval

/-!
Execution preserves callback and method effects even for exceptions caught
inside assert.throws. No failure of the reader or interpreter stands for a
successful exception check. The helper uses both an enumeration test and
a destructive delete on the live object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

structure Inputs where
  method : Method
  receiver : V
  property : V
  argument : V
  heap : World
  deriving Repr, Lean.ToExpr

def evalArg (h : World) : Option Expr → Option (V × World)
  | none => some (.undef,h)
  | some e => evaluate h e

def Call.inputs (c : Call) (h : World) : Option Inputs := do
  let (m,receiver) ← c.callee.resolve h
  let (v,t) ← evaluate h c.property
  let (arg,u) ← evalArg t c.argument
  return ⟨m,receiver,v,arg,u⟩

def Inputs.log (a : Inputs) (r : Objects.Completion V) (t : World) : World :=
  record t (.action a.method a.receiver a.property a.argument r)

def Call.run (c : Call) (h : World) : Option Response := do
  let a ← c.inputs h
  let (r,t) ← Legacy.run operations a.heap a.method a.receiver a.property a.argument
  return (r,a.log r t)

def Term.normal (h : World) : Term → Option (V × World)
  | .expr e => evaluate h e
  | .invoke c => do
    let (.normal v,t) ← c.run h | none
    return (v,t)

def matchesError (test : Bool) (h : World) : Objects.Completion V → Bool
  | .typeError => !test
  | .throwValue (.object i) =>
    test && (h.node i).any (fun o => decide (o.prototype = some testPrototype ∧ o.own (key "constructor") = none)) &&
      (h.node testPrototype).any fun p =>
        decide (p.own (key "constructor") = some (.data (.object testConstructor) true false true))
  | _ => false

def flags := [(key "enumerable",flag true),(key "configurable",flag true)]

def verify (h : World) (x : String) (k : Key) (wanted : List (Key × V)) : Option World := do
  guard (decide (wanted = flags))
  let .string _ := k | none
  let .object id ← bindingValue h x | none
  guard (ordinaryPath h id h.nodes.length)
  let o ← h.node id
  let some (.accessor _ _ true true) := o.own k | none
  let (.normal true,t) ← Properties.delete h id k | none
  return record t (.verified id k)

def phase (h : World) : Command → Option World
  | .declare _ none => some h
  | .declare x (some e) => do
    let (v,t) ← e.normal h
    assign t x v
  | .assign dest e => do
    let (v,t) ← e.normal h
    match dest with
    | none => return t
    | some x => assign t x v
  | .same lhs rhs => do
    let (v,t) ← lhs.normal h
    let (w,u) ← rhs.normal t
    guard (Properties.same v w)
    return record u (.same v w)
  | .throws test c => do
    let (r,t) ← c.run h
    guard (matchesError test t r)
    return record t (.caught test)
  | .verify x k wanted => verify h x k wanted

def step (h : World) (c : Command) : Option World := do
  let t ← phase h c
  guard (decide (t.extra.invalid = false))
  return t

def prepare (h : World) : Command → Option World
  | .declare x _ => reserve h x
  | _ => some h

def process (next : World → Command → Option World) (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do process next (← next h c) cs

def run (cs : List Command) : Option World := do
  process step (← process prepare initial cs) cs

def Term.calls : Term → Bool
  | .invoke _ => true
  | _ => false

def Command.calls : Command → Bool
  | .declare _ (some e) | .assign _ e => e.calls
  | .same x y => x.calls || y.calls
  | .throws .. => true
  | _ => false

def Command.observes : Command → Bool
  | .same .. | .throws .. | .verify .. => true
  | _ => false

def Command.helper : Command → Bool
  | .verify .. => true
  | _ => false

def relevant (helper : Bool) (cs : List Command) : Bool :=
  cs.any Command.calls && cs.any Command.observes && decide (cs.any Command.helper = helper)
end JsProof.Test262.LegacyAccessors
