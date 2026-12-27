import Test262AsyncConstructCreate

/-!
ECMA-262 §§10.1.14 and 20.2.1.1.1. Reflect.construct uses the foreign
newTarget for the function's internal prototype, but retains the local
global environment and local async generator prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct.Foreign
open GeneratorMeta (World V Store key fn link hidden generatorBase generatorProto
  objectProto functionProto generatorCtor poisonCall ancestor)
open Objects (ObjectId Object Get Set)

def bObject : ObjectId := 12
def bFunction : ObjectId := 13
def bBase : ObjectId := 14
def bCtor : ObjectId := 15
def bFunctionCtor : ObjectId := 16
def aObjectCtor : ObjectId := 17
def targetProto : ObjectId := 18
def target : ObjectId := 19
def globalA : ObjectId := 20

def targetObject (v : V) : Object :=
  fn bFunction "anonymous" 0 [(key "prototype",.data v true false false)]

/-- A is the running AsyncGeneratorFunction's realm, B the ordinary
    newTarget's realm. Include only observed fields of foreign builtins. -/
def pair (v : V) : World :=
  let initial := AsyncMeta.initial .plain
  {initial with
    heap := {extra := (),nodes := initial.heap.nodes ++ [
      {}, fn bObject "" 0 [hidden "constructor" (.object bFunctionCtor) true],
      {prototype := some bFunction,properties := [hidden "constructor" (.object bCtor)]},
      fn bFunctionCtor "AsyncGeneratorFunction" 1 [link bBase false],
      fn bFunction "Function" 1 [link bFunction false],
      fn functionProto "Object" 1 [link objectProto false],
      {prototype := some bObject,properties := [hidden "constructor" (.object target) true]},
      targetObject v,{prototype := some objectProto}]}
    slots := [(bFunction,.builtIn),(bCtor,.generatorCtor),(bFunctionCtor,.ctor),
      (aObjectCtor,.ctor),(target,.ordinary)] ++ initial.slots}

def fresh := pair (.object targetProto)

def put (h : World) (id : Nat) (name : String) (value : V) : Option World := do
  let (.normal true,next) ← Objects.set poisonCall h.heap id (key name) value (.object id) 12 | none
  pure {h with heap := next}

theorem target_write (before after : V) :
    put (pair before) target "prototype" after = some (pair after) ∧
    Set poisonCall (pair before).heap target (key "prototype") after (.object target) 12
      (.normal true,(pair after).heap) ∧
    Get poisonCall (pair after).heap target (key "prototype") (.object target) 12
      (.normal after,(pair after).heap) :=
  ⟨rfl,Objects.set_iff.mpr rfl,Objects.get_iff.mpr rfl⟩

/-- Only the fixed constructible target is admitted, created from the
    foreign Function constructor. Its Realm record supplies the fallback. -/
def getProto (h : World) : Option ObjectId := do
  guard (h.role generatorCtor).constructible
  guard (h.role target).constructible
  match ← h.data target (key "prototype") with
  | .object i => pure i
  | _ =>
    let .object i ← h.data bCtor (key "prototype") | none
    pure i

theorem from_realm (d : Values.Datum) (symbol i : Nat) :
    getProto (pair (.primitive d)) = some bBase ∧
    getProto (pair (.symbol symbol)) = some bBase ∧
    getProto (pair (.object i)) = some i ∧ bBase ≠ generatorBase :=
  ⟨rfl,rfl,rfl,by decide⟩

inductive Work where
  | empty | increment (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Created where
  id : ObjectId
  home : ObjectId
  work : Work
  deriving Repr, DecidableEq

/-- The metadata layer's builtIn marker supplies only the callable
    capability. Created.work holds the separate dynamic body. -/
def allocate (h : World) (base : Nat) (work : Work) : Created × World :=
  let (p,t) := h.fresh .instanceProto GeneratorMeta.prototypeObject
  let (id,t) := t.fresh .builtIn (fn base "anonymous" 0 [link p true])
  (⟨id,globalA,work⟩,t)

def reflect (h : World) (args : List Values.Text) : Option (Created × World) := do
  let work ← match ← compile args with
    | .executable ⟨[],.empty⟩ => some Work.empty
    | .increment n => some (.increment n)
    | _ => none
  pure (allocate h (← getProto h) work)

theorem fresh_layout (replacement : V) (base : Nat) (work : Work) :
    let (made,t) := allocate (pair replacement) base work
    made.work = work ∧ made.home = globalA ∧
    t.parent made.id = some (.object base) ∧
    t.data made.id (key "prototype") = some (.object 21) ∧
    t.parent 21 = some (.object generatorProto) ∧
    (t.role made.id).callable = true ∧ (t.role made.id).constructible = false ∧
    t.heap.node 21 = some GeneratorMeta.prototypeObject ∧
    (pair replacement).heap.node 21 = none ∧ (pair replacement).heap.node made.id = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncConstruct.Foreign
