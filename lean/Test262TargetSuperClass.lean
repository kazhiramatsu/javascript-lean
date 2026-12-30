import Test262TargetSuperStep

/-!
Place fresh classes on separate constructor and prototype chains, checking the superclass selection against real descriptors. Lexical class bindings are distinct from global var properties. Super construction receives the selected newTarget independently of the current function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TargetSuper
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open CallTarget (slot global read save call null initial Store enter)

def proto (parent : Option ObjectId) (ctor : ObjectId) : Object :=
  { prototype := parent, properties := [GeneratorMeta.hidden "constructor" (.object ctor) true] }

def constructor (name : String) (length base p : Nat) :=
  GeneratorMeta.fn base name length [GeneratorMeta.link p false]

def fresh (parent : ClassDefinition.Parent) (name : String) (length : Nat) (h : Store) :=
  let p := h.nodes.length
  let t := (h.allocate (proto parent.proto (p+1))).2
  (t.allocate (constructor name length parent.ctor p)).2

def origin : ClassDefinition.Parent := ⟨1,some 0⟩

def inherited (h : Store) (i : ObjectId) :=
  Objects.get deny h i (key "prototype") (.object i) h.nodes.length

def extendsFrom (h : Store) (i p : ObjectId) :=
  ClassDefinition.Selected (ClassDefinition.Callable.ordinary.ops i 1 inherited)
    h (.object i) (.normal ⟨i,some p⟩,h) ∧
  Get deny h i (key "prototype") (.object i) h.nodes.length (.normal (.object p),h)

theorem heritage {h i p} (ok : inherited h i = some (.normal (.object p),h)) :
    extendsFrom h i p := by
  refine ⟨ClassDefinition.select_iff.mp ?_,get_iff.mpr ok⟩
  exact ClassDefinition.through_get (h:=h) (t:=h) (v:=.object p)
    ((ClassDefinition.gate_exact i 1 inherited).mpr .ordinary) ok

theorem materialized (par : ClassDefinition.Parent) (name : String) (n : Nat) (h : Store) :
    let p := h.nodes.length
    let u := fresh par name n h
    h.node p = none ∧ h.node (p+1) = none ∧
    u.node p = some (proto par.proto (p+1)) ∧
    u.node (p+1) = some (constructor name n par.ctor p) ∧
    ∀ i o, h.node i = some o → u.node i = some o := by
  let p := h.nodes.length
  let x := proto par.proto (p+1)
  let t := (h.allocate x).2
  let y := constructor name n par.ctor p
  have size : t.nodes.length = p+1 := by
    change (h.nodes ++ [x]).length = _
    rw [List.length_append]
    rfl
  have no := t.allocate_fresh y
  have made := t.node_allocate y
  change t.node t.nodes.length = none at no
  change (t.allocate y).2.node t.nodes.length = some y at made
  rw [size] at no made
  refine ⟨h.allocate_fresh x,?_,Heap.allocate_preserves (h.node_allocate x) y,made,
    fun i o known => Heap.allocate_preserves (Heap.allocate_preserves known x) y⟩
  cases found : h.node (p+1) with
  | none => rfl
  | some o => exact nomatch no.symm.trans (Heap.allocate_preserves found x)

abbrev Binding := String × ObjectId

def reserve (strict : Bool) (env : TopLevel.Env) : List Binding → Option TopLevel.Env
  | [] => some env
  | (name,_)::tail => do
    let t ← env.declare (.script strict) (key name) .mutable
    reserve strict t tail

def commit (env : TopLevel.Env) : List Binding → Option TopLevel.Env
  | [] => some env
  | (name,id)::tail => do
    let t ← env.initialize (key name) (.object id)
    commit t tail

def lexically (strict : Bool) (o : Object) (names : List Binding) : Option TopLevel.Env := do
  commit (← reserve strict ⟨o,[]⟩ names) names

def baseBody (which : Key) (f n : ObjectId) (xs : List V) : FunctionNew.Base.Body Unit :=
  fun self h => do
    let v ← CallTarget.getNewTarget [some (enter f n xs (some self))]
    let t ← GlobalVar.write global h which .undef v
    return (.normal .undef,t)

def build (fn : ObjectId → ObjectId → List V → FunctionNew.Base.Body Unit) :
    Build := fun h f xs n => do
  let (.normal (.object i),t) ← FunctionNew.Base.construct deny (fn f n xs) 0 n h.nodes.length h
    | none
  return (i,t)

def noBody (_ _ : ObjectId) (_ : List V) : FunctionNew.Base.Body Unit := FunctionNew.noop

def explicit (i p : ObjectId) (next : Build) (inputs : List V) : Build :=
  fun h f _ n => do
    guard (i = f)
    let (.normal self,t) := SuperCall.run (ops i p (args inputs) next) n ⟨h,none⟩ | none
    guard (t.bound = some self)
    return (self,t.heap)

theorem explicit_done {i p next inputs n h t self}
    (ok : Ran i p (args inputs) next n ⟨h,none⟩ (.normal self,⟨t,some self⟩))
    (actuals : List V) : explicit i p next inputs h i actuals n = some (self,t) := by
  unfold explicit
  have gate : guard (f:=Option) (i = i) = some () := by unfold guard; rw [ite_eq_left rfl];rfl
  rw [gate]
  have called := SuperCall.run_iff.mpr ok
  apply Assign.bind_some_iff.mpr
  refine ⟨_,rfl,?_⟩
  rw [called]
  have ready : guard (f:=Option) (some self = some self) = some () := by
    unfold guard;rw [ite_eq_left rfl];rfl
  exact Assign.bind_some_iff.mpr ⟨_,ready,rfl⟩

end JsProof.Test262.TargetSuper
