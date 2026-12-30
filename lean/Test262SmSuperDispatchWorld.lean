import Test262SmSuperDispatchRead

/-!
ClassDefinitionEvaluation selects the two parent links independently. The environment stores actual lexical names. Only a recorded base, Math.sin or Function.prototype is eligible for dispatch in this script profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

inductive Flavor where
  | base (payload : Option Nat)
  | child (form : Form)

structure Binding where
  ctor : Nat
  flavor : Flavor

structure RealmState where
  heap : Store
  names : List (String × Binding) := []
  baseCode : List (Nat × Option Nat) := []
  errors : TryCatch.World := HarnessSelf.initial
  probes : Nat := 0
  last : V := .undef

def sin := 4
def initial : RealmState :=
  {heap:=(FunctionNew.start.allocate (GeneratorMeta.fn 1 "sin" 1)).2}

def RealmState.lookup (s : RealmState) (x : String) := Classes.lookup x s.names

def RealmState.base (s : RealmState) (x : String) : Option Nat := do
  let some ⟨i,.base _⟩ := s.lookup x | none
  pure i

def RealmState.derived (s : RealmState) (x : String) : Option (Nat × Form) := do
  let some ⟨i,.child f⟩ := s.lookup x | none
  pure (i,f)

def RealmState.insert (s : RealmState) (x : String) (parent : ClassDefinition.Parent)
    (kind : Flavor) : RealmState :=
  let i := s.heap.nodes.length+1
  let bases := match kind with
    | .base n => (i,n)::s.baseCode
    | .child _ => s.baseCode
  {s with
    heap:=TargetSuper.fresh parent x 0 s.heap
    baseCode:=bases
    names:=(x,⟨i,kind⟩)::s.names}

theorem inserted (s : RealmState) (x : String) (parent : ClassDefinition.Parent)
    (kind : Flavor) :
    let t := s.insert x parent kind
    let i := s.heap.nodes.length
    s.heap.node i = none ∧ s.heap.node (i+1) = none ∧
    t.lookup x = some ⟨i+1,kind⟩ ∧
    t.heap.node i = some (TargetSuper.proto parent.proto (i+1)) ∧
    t.heap.node (i+1) = some (TargetSuper.constructor x 0 parent.ctor i) ∧
    (∀ j o, s.heap.node j = some o → t.heap.node j = some o) := by
  have shape := TargetSuper.materialized parent x 0 s.heap
  refine ⟨shape.1,shape.2.1,?_,shape.2.2⟩
  change Classes.lookup x ((x,_)::_) = _
  rw [Classes.lookup,ite_eq_left rfl]

def classify (s : RealmState) (i : Nat) : Option Bool :=
  if i = sin ∨ i = 1 then some false else
  match Classes.lookup i s.baseCode with
  | none => none
  | some _ => some true

theorem bad_iff {s i} : classify s i = some false ↔ i = sin ∨ i = 1 := by
  unfold classify
  constructor
  · intro h
    by_cases known : i = sin ∨ i = 1
    · exact known
    rw [ite_eq_right known] at h
    cases found : Classes.lookup i s.baseCode <;> rw [found] at h <;> cases h
  · intro known
    rw [ite_eq_left known]

def heritage (s : RealmState) : ClassDefinition.Heritage Unit where
  functionPrototype := 1
  constructor i := (classify s i).getD false
  read := TargetSuper.inherited

def reference (s : RealmState) : Option String → Option V
  | none => some (.primitive .null)
  | some x => do pure (.object (← s.base x))

def inheritFrom (s : RealmState) (x : Option String) :
    Option (ClassDefinition.Parent × Store) := do
  let v ← reference s x
  let some (.normal par,t) := ClassDefinition.select (heritage s) s.heap v | none
  pure (par,t)

theorem inherits_iff {s x par t} :
    inheritFrom s x = some (par,t) ↔ ∃ v, reference s x = some v ∧
      ClassDefinition.Selected (heritage s) s.heap v (.normal par,t) := by
  constructor
  · intro ok
    obtain ⟨v,hit,done⟩ := unpack ok
    refine ⟨v,hit,ClassDefinition.select_iff.mp ?_⟩
    cases read : ClassDefinition.select (heritage s) s.heap v with
    | none => rw [read] at done;cases done
    | some r =>
      rw [read] at done
      cases r with
      | mk c u => cases c <;> cases done;rfl
  · rintro ⟨v,hit,ok⟩
    refine repack hit ?_
    rw [ClassDefinition.select_iff.mpr ok]
    rfl

theorem null_parent (s : RealmState) :
    inheritFrom s none = some (⟨1,none⟩,s.heap) := rfl

end JsProof.Test262.SmSuperDispatch
