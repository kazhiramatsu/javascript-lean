import Test262ClassForwardArgsMemory

/-!
The parent always receives the argument list of the explicit super call and the child's newTarget. Argument inspection in the child precedes receiver binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassForwardArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)

open TargetSuper (fresh origin extendsFrom heritage build args Ran explicit explicit_done)
open FunctionNew (deny)
open CallTarget (Store)
open ClassCaptureArgs (OwnRead actual_length actual_index)

structure Child where
  ownArgs : Pair
  forwarding : Pair
  checked : Observed
  arity : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  initial : Pair
  base : Observed
  sub : Child
  sub2 : Child
  totals : Observed
  deriving Repr, Lean.ToExpr

def beforeBase := fresh origin "Base" 0 start
def afterBase := raised "base" 0 (born 3 beforeBase)
def beforeSub := fresh ⟨4,some 3⟩ "Subclass" 0 afterBase
def inSub := raised "subclass" 0 beforeSub
def afterSub := raised "base" 1 (born 6 inSub)
def beforeSecond := fresh ⟨4,some 3⟩ "Subclass2" 2 afterSub
def inSecond := raised "subclass2" 0 beforeSecond
def finalHeap := raised "base" 2 (born 9 inSecond)

structure Constructed (p : Observed) (x : Pair) (n ctor proto instanceId : Nat)
    (h t : Store) : Prop where
  input : Inspected x p
  lookup : Get deny h ctor (key "prototype") (.object ctor) h.nodes.length
    (.normal (.object proto),h)
  allocation : h.allocate (FunctionNew.Base.fresh 0 (.object proto)) = (instanceId,born proto h)
  changed : Incremented (born proto h) "base" n t
  invoked : FunctionNew.Base.Constructed deny (frame p n 4 ctor x.values) 0 ctor
    h.nodes.length h (.normal (.object instanceId),t)
  receiver : t.node instanceId = some (FunctionNew.Base.fresh 0 (.object proto))

theorem constructed {p x n ctor proto instanceId h t}
    (checked : Inspected x p)
    (lookup : Objects.get deny h ctor (key "prototype") (.object ctor) h.nodes.length =
      some (.normal (.object proto),h))
    (made : h.allocate (FunctionNew.Base.fresh 0 (.object proto)) = (instanceId,born proto h))
    (step : Incremented (born proto h) "base" n t)
    (kept : t.node instanceId = some (FunctionNew.Base.fresh 0 (.object proto))) :
    Constructed p x n ctor proto instanceId h t :=
  ⟨checked,get_iff.mpr lookup,made,step,
    .entered (out := (.normal .undef,t)) (get_iff.mpr lookup) made
      (accepted checked n 4 ctor instanceId _ _ step),kept⟩

theorem Constructed.forwards {p x n ctor proto instanceId h t}
    (step : Constructed p x n ctor proto instanceId h t) :
    build (frame p n) h 4 x.values ctor = some (instanceId,t) := by
  rw [build,FunctionNew.Base.construct_iff.mpr step.invoked]
  rfl

structure Derived (c : Child) (base : Observed) (k : String) (n ctor proto instanceId : Nat)
    (h inside t : Store) : Prop where
  changed : Incremented h k 0 inside
  unbound : TargetSuper.value ⟨inside,none⟩ = (.error .uninitialized,⟨inside,none⟩)
  input : Inspected c.ownArgs c.checked
  baseCall : Constructed base c.forwarding n ctor proto instanceId inside t
  bound : Ran ctor 4 (args c.forwarding.values) (build (frame base n)) ctor
    ⟨inside,none⟩ (.normal instanceId,⟨t,some instanceId⟩)
  done : explicit ctor 4 (build (frame base n)) c.forwarding.values inside ctor
    c.ownArgs.values ctor = some (instanceId,t)
  arity : Read t ctor "length" c.arity

theorem derived {c base k n ctor proto instanceId h inside t}
    (step : Incremented h k 0 inside)
    (input : Inspected c.ownArgs c.checked)
    (baseCall : Constructed base c.forwarding n ctor proto instanceId inside t)
    (parent : TargetSuper.parent ctor ⟨inside,none⟩ = (.ok 4,⟨inside,none⟩))
    (arity : Read t ctor "length" c.arity) :
    Derived c base k n ctor proto instanceId h inside t := by
  have call : Ran ctor 4 (args c.forwarding.values) (build (frame base n)) ctor
      ⟨inside,none⟩ (.normal instanceId,⟨t,some instanceId⟩) :=
    TargetSuper.super_enter parent rfl rfl baseCall.forwards
  exact ⟨step,rfl,input,baseCall,call,explicit_done call _,arity⟩

def Access (t : Store) (n : Observed) :=
  Read t 2 "base" n.size ∧ Read t 2 "subclass" n.first ∧ Read t 2 "subclass2" n.second

def Claims (p : Program) : Prop :=
  p.sub.arity = 0 ∧ p.sub2.arity = 2 ∧ p.totals.size = 3 ∧
    p.totals.first = 1 ∧ p.totals.second = 1

structure Effects (p : Program) : Prop where
  direct : Constructed p.base p.initial 0 4 3 5 beforeBase afterBase
  firstExtends : extendsFrom afterBase 4 3
  first : Derived p.sub p.base "subclass" 1 7 6 8 beforeSub inSub afterSub
  secondExtends : extendsFrom afterSub 4 3
  second : Derived p.sub2 p.base "subclass2" 2 10 9 11 beforeSecond inSecond finalHeap
  counts : Access finalHeap p.totals
  claims : Claims p
  preserve : finalHeap.node 5 = some (FunctionNew.Base.fresh 0 (.object 3)) ∧
    finalHeap.node 8 = some (FunctionNew.Base.fresh 0 (.object 6))

end JsProof.Test262.ClassForwardArgs
