import Test262IteratorProposalValidation

/-! The receiver of repeated size checks is a single empty generator.
A return from suspendedStart or completed produces a fresh done result.
No body step is needed for a rejected size or mode. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalGenerator
open Objects
open GeneratorMeta (V key)
open IteratorTrace (root arrayProto)
open IteratorCrossBrand (leaveFn nextFn)
open IteratorProposalValidation (Argument)
open IteratorShape (ordinaryFunction)

inductive Phase where
  | suspendedStart | completed
  deriving Repr

structure Activation where
  method : ObjectId
  self : ObjectId
  reply : V
  deriving Repr

structure Cell where
  phase : Phase := .suspendedStart
  closed : Nat := 0
  symbols : Symbols.Pool := []
  conversion : Option Activation := none
  converted : Bool := false
  invalid : Bool := false
  deriving Repr

abbrev Memory := Heap Cell

def home : IteratorTrace.Memory :=
  let ctor := IteratorPlan.ctorObject (IteratorProposal.initial.nodes.length + 1)
    (some IteratorShape.functionProto)
  let proto : Object := {prototype := some root, properties := [(key "constructor",IteratorPlan.hidden IteratorProposal.initial.nodes.length)]}
  ((IteratorProposal.initial.allocate ctor).2.allocate proto).2

def rangeId := IteratorProposal.initial.nodes.length

def prepare : Option (ObjectId × Memory) := do
  let (id,h) ← IteratorCrossBrand.generate home
  return (id,⟨h.nodes,{}⟩)

def Ready (i : ObjectId) (h : Memory) :=
  ∃ t, IteratorCrossBrand.Generated home i t ∧ h = ⟨t.nodes,{}⟩

theorem ready {i h} (ok : prepare = some (i,h)) : Ready i h := by
  unfold prepare at ok
  obtain ⟨⟨j,t⟩,made,same⟩ := Assign.bind_some_iff.mp ok
  cases same
  exact ⟨t,IteratorCrossBrand.generated made,rfl⟩

def done (h : Memory) (returned : Bool) : Outcome Cell V :=
  let count := if returned then h.extra.closed+1 else h.extra.closed
  let t := {h with extra := {h.extra with phase := .completed, closed := count}}
  let result := IteratorResult.create t root .undef true
  (.normal (.object result.1),result.2)

def invalid (h : Memory) : Outcome Cell V :=
  (.typeError,{h with extra := {h.extra with invalid := true}})

def call (it : ObjectId) : Calls Cell := fun f self args h =>
  if f = leaveFn ∧ self = .object it ∧ args = [] then done h true
  else if f = nextFn ∧ self = .object it ∧ args = [] then done h false
  else
    match h.extra.conversion with
    | some a =>
      if f = a.method ∧ self = .object a.self ∧ args = [] then
        (.normal a.reply,{h with extra := {h.extra with converted := true}})
      else invalid h
    | none => invalid h

def context (it : ObjectId) : Iteration.Guard.Context Cell :=
  let callable := fun (h : Memory) f =>
    f == leaveFn || f == nextFn || h.extra.conversion.any (fun a => a.method == f)
  ⟨⟨call it,callable⟩,0,fun _ => none,fun h =>
    let (i,t) := h.allocate {prototype := some (rangeId + 1)}
    (.object i,t)⟩

theorem generator_return (it : ObjectId) (h : Memory) :
    ∃ i t, call it leaveFn (.object it) [] h = (.normal (.object i),t) ∧
      h.node i = none ∧ t.node i = some (IteratorResult.object root .undef true) ∧
      t.extra.phase = .completed ∧ t.extra.closed = h.extra.closed + 1 := by
  have ok : leaveFn = leaveFn ∧ Value.object it = .object it ∧ ([] : List V) = [] :=
    ⟨rfl,rfl,rfl⟩
  rw [call,ite_eq_left ok]
  let start := {h with extra := {h.extra with phase := .completed,closed := h.extra.closed+1}}
  have fresh := IteratorResult.created start root .undef true
  exact ⟨_,_,rfl,fresh.1,fresh.2.1,rfl,rfl⟩

inductive Expression where
  | simple (a : Argument)
  | symbol
  | empty
  | array (items : List Nat)
  | hook (valueOf : Bool) (result : ArrayScripts.Constant)
  deriving Repr, Lean.ToExpr

def omitted := Expression.simple (.constant .undef)

def newObject (h : Memory) (o : Object) : V × Memory :=
  let fresh := h.allocate o
  (.object fresh.1,fresh.2)

def eval (h : Memory) : Expression → Option (V × Memory)
  | .simple a => do return (← a.eval,h)
  | .symbol =>
    let (id,pool) := Symbols.reserve (.localId h.extra.symbols.length none) h.extra.symbols
    some (.symbol id,{h with extra := {h.extra with symbols := pool}})
  | .empty => some (newObject h {prototype := some root})
  | .array items => do
    let array ← Arrays.literal (some arrayProto)
      (items.map fun n => some (.primitive (.number (.ofNat n))))
    return newObject h array
  | .hook valueOf result =>
    let (fn,t) := h.allocate ordinaryFunction
    let name := if valueOf then "valueOf" else "toString"
    let (id,u) := t.allocate {prototype := some root, properties := [(key name,.fresh (.object fn))]}
    let a : Activation := ⟨fn,id,.primitive result.value⟩
    some (.object id,{u with extra := {u.extra with conversion := some a,converted := false}})

theorem hook_object (h : Memory) (valueOf : Bool) (result : ArrayScripts.Constant) :
    ∃ i t a, eval h (.hook valueOf result) = some (.object i,t) ∧
      t.extra.conversion = some a ∧ a.self = i ∧ t.extra.converted = false :=
  ⟨_,_,_,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.IteratorProposalGenerator
