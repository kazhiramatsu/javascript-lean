import Test262SmClassBoundRead
import Test262SmSuperDispatchChange
import ObjectBoundMetadataRules
import ObjectBoundConstruct

/-!
Function constructor with a derived newTarget and two bound calls. Each wrapper copies the target's current internal prototype and owns its own receiver and metadata. Resetting the target leaves the earlier wrapper unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBound
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)

open SmSuperDispatch (Plan Invoked forward_iff)
open SmClassProperty (functionRealm hasInstance)

def realm :=
  let proto := (((FunctionNew.functionParent.put (key "bind")
     (.data (.object 4) true false true)).put hasInstance
     (.data (.object 5) false false false)).put (key "call") (.data (.object 6) true false true))
  ((functionRealm.setNode 1 proto).allocate (fn 1 "call" 1)).2

def derived := TargetSuper.fresh ⟨3,some 1⟩ "func" 0 realm

def dynamic (h : Store) (i : Nat) :=
  let (proto,t) := h.allocate (FunctionNew.ordinaryPrototype (h.nodes.length+1))
  t.allocate (fn i "anonymous" 1 [link proto true])

def initial := (dynamic derived 7).2

def create : TargetSuper.Build := fun h f xs n => do
  guard (f = 3 ∧ xs = [str "x",.primitive (.text bodyText)])
  let .object i ← Indexed.read h n (key "prototype") | none
  pure (dynamic h i)

def invoke : Plan := ⟨8,fun f => if f = 3 then some true else none,create⟩

structure FunctionSubclass (p : Program) : Prop where
  spelling : Spelled p
  selected : TargetSuper.extendsFrom realm 3 1
  links : derived.node 7 = some (TargetSuper.proto (some 1) 8) ∧
    derived.node 8 = some (TargetSuper.constructor "func" 0 3 7)
  entered : Invoked invoke .implicit [.primitive (.text p.parameter),.primitive (.text p.source)]
    8 ⟨derived,none⟩ (.normal 10,⟨initial,none⟩)
  inherited : Indexed.read derived 8 (key "prototype") = some (.object 7)
  created : derived.node 9 = none ∧ derived.node 10 = none ∧
    initial.node 9 = some (FunctionNew.ordinaryPrototype 10) ∧
    initial.node 10 = some (fn 7 "anonymous" 1 [link 9 true])
  method : Indexed.read initial 10 (key "bind") = some (.object 4)

theorem created {p} (ok : Spelled p) : FunctionSubclass p := by
  obtain ⟨_,_,first,second,_⟩ := TargetSuper.materialized ⟨3,some 1⟩ "func" 0 realm
  refine ⟨ok,TargetSuper.heritage rfl,⟨first,second⟩,?_,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  rw [ok.1,ok.2.1]
  exact forward_iff.mp rfl

def instanceOps : HasInstance.Ops Unit where
  callable _ i := decide (i = 8)
  target _ _ := none
  delegate _ _ _ := none
  prototype := TargetSuper.inherited
  walk := HasInstance.ordinaryWalk

def receiver (x : Experiment) : Object :=
  {prototype:=some 0,properties:=[(key "bar",.fresh (num x.receiver))]}

def captured (x : Experiment) (i : Nat) : BoundForward.Binding :=
  ⟨10,.object i,[num x.capture]⟩

def bound (h : Store) (x : Experiment) (parent : Option Nat) :=
  ((h.allocate (receiver x)).2.allocate
    {prototype:=parent,properties:=GeneratorMeta.metadata "bound anonymous" 0}).2

def first (p : Program) := bound initial p.first (some 7)
def detached (p : Program) := (first p).setNode 10
  {prototype:=none,properties:=(fn 7 "anonymous" 1 [link 9 true]).properties}
def last (p : Program) := bound (detached p) p.detached none

structure Wrapper (h : Store) (x : Experiment) (b : Store) (i : Nat) (proto : Option Nat) : Prop where
  fresh : h.node i = none ∧ h.node (i+1) = none
  allocated : h.nodes.length = i
  created : BoundMetadata.Bound deny 10 1 (h.allocate (receiver x)).2 (.normal (i+1),b)
  raw : Indexed.read b i (key "bar") = some (num x.receiver)
  length : Indexed.read b (i+1) (key "length") = some (num 0)
  name : Indexed.read b (i+1) (key "name") = some (str "bound anonymous")
  copied : Lineage.direct b (i+1) = some (.normal (Prototypes.encode proto),b)

structure Wrapped (p : Program) : Prop where
  before : Wrapper initial p.first (first p) 11 (some 7)
  hook : Indexed.read (first p) 8 hasInstance = some (.object 5)
  inherits : HasInstance.ResultOf instanceOps (first p) (.object 8) (.object 12) (.normal true,first p)
  change : SmSuperDispatch.Changed (first p) 10 none (detached p)
  missing : Indexed.read (detached p) 10 (key "bind") = some .undef
  alternate : Indexed.read (detached p) 3 (key "prototype") = some (.object 1) ∧
    Indexed.read (detached p) 1 (key "bind") = some (.object 4) ∧
    Indexed.read (detached p) 4 (key "call") = some (.object 6)
  after : Wrapper (detached p) p.detached (last p) 13 none
  retained : Lineage.direct (last p) 12 = some (.normal (.object 7),last p)
  comparison : ∀ r : Boxing.Realm Unit,
    Lineage.objectGet r (last p) (.object 14) = some (.normal (.primitive .null),last p)

theorem first_wrapper (p : Program) : Wrapper initial p.first (first p) 11 (some 7) :=
  ⟨⟨rfl,rfl⟩,rfl,BoundMetadata.bind_iff.mp rfl,rfl,rfl,rfl,rfl⟩

theorem second_wrapper (p : Program) : Wrapper (detached p) p.detached (last p) 13 none :=
  ⟨⟨rfl,rfl⟩,rfl,BoundMetadata.bind_iff.mp rfl,rfl,rfl,rfl,rfl⟩

theorem wraps (p : Program) : Wrapped p :=
  ⟨first_wrapper p,rfl,HasInstance.run_iff.mp rfl,SmSuperDispatch.update_iff.mp rfl,rfl,
   ⟨rfl,rfl,rfl⟩,second_wrapper p,rfl,fun _ => rfl⟩

end JsProof.Test262.SmClassBound
