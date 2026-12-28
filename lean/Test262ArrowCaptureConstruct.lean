import Test262ArrowCaptureArguments

/-!
ECMA-262 (2025), ordinary [[Construct]], OrdinaryCallBindThis and Assignment.
The assignment target is a member expression, hence no NamedEvaluation using
the property key. Create the anonymous closure in the constructor environment,
then use ordinary Set. The constructor falls through, returning its receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowCapture
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open GeneratorMeta (fn flag hidden)
open Objects.ArrayCallback (bindThis)

/-- Each constructor assignment stores one arrow. A bound wrapper may be
allocated subsequently, but never replaces that stored closure. -/
structure Memory where
  stored : Option (ObjectId × Closure) := none
  calls : Nat := 0
  constructed : Nat := 0

abbrev Store := Heap Memory

def parent : Object :=
  fn 0 "" 0 [hidden "apply" (.object 2) true, hidden "call" (.object 3) true,
    hidden "bind" (.object 4) true]

def initial : Store :=
  ⟨[{},parent,fn 1 "apply" 2,fn 1 "call" 1,fn 1 "bind" 1,{prototype := some 0}],{}⟩

def globalId : ObjectId := 5
def protoId : ObjectId := 6
def constructorId : ObjectId := 7
def otherId : ObjectId := 8

def literal : Object := {prototype := some 0}

def prepare (withOther : Bool) : Store :=
  let (_,h) := FunctionNew.ordinary initial "F" 0
  if withOther then (h.allocate literal).2 else h

theorem ready (withOther : Bool) :
    (prepare withOther).node protoId = some (FunctionNew.ordinaryPrototype constructorId) ∧
    (prepare withOther).node constructorId = some (FunctionNew.ordinaryFunction "F" 0 protoId) ∧
    (prepare withOther).node otherId = (if withOther then some literal else none) := by
  cases withOther <;> exact ⟨rfl,rfl,rfl⟩

def deny : Objects.Calls Memory := fun _ _ _ h => (.typeError,h)

def closure (owner : Home) (body : Body) : Closure :=
  ⟨.function owner [],"_",body⟩

def arrow := fn 1 "" 1

theorem arrow_metadata :
    arrow.own (key "name") = some (.data (str "") false false true) ∧
    arrow.own (key "length") = some (.data (num 1) false false true) ∧
    arrow.own (key "prototype") = none := ⟨rfl,rfl,rfl⟩

def save (h : Store) (i : ObjectId) (c : Closure) : Store :=
  {h with extra := {h.extra with stored := some (i,c)}}

def store (h : Store) (owner : Home) (body : Body) : Option Store := do
  let .object receiver := owner.receiver | none
  let (i,t) := h.allocate arrow
  let u := save t i (closure owner body)
  let (.normal true,z) ← Objects.set deny u receiver (key "af") (.object i) owner.receiver 3 | none
  pure z

structure Stored (h : Store) (receiver : ObjectId) (target : Option ObjectId)
    (body : Body) (z : Store) : Prop where
  created : ∃ i t,
    h.allocate arrow = (i,t) ∧ h.node i = none ∧ t.node i = some arrow ∧
    Objects.Set deny (save t i (closure ⟨.object receiver,target⟩ body)) receiver
      (key "af") (.object i) (.object receiver) 3 (.normal true,z)

theorem stored_iff {h receiver target body z} :
    store h ⟨.object receiver,target⟩ body = some z ↔ Stored h receiver target body z := by
  constructor
  · intro ok
    obtain ⟨⟨result,t⟩,put,after⟩ := unpack ok
    cases result with
    | normal success =>
      cases success with
      | false => cases after
      | true =>
        cases Option.some.inj after
        exact ⟨_,_,rfl,h.allocate_fresh arrow,h.node_allocate arrow,Objects.set_iff.mpr put⟩
    | _ => cases after
  · rintro ⟨i,t,allocated,_,_,put⟩
    cases allocated
    exact repack (Objects.set_iff.mp put) rfl

def assign (body : Body) : FunctionNew.Base.Body Memory := fun receiver h => do
  let t ← store h ⟨.object receiver,some constructorId⟩ body
  pure (.normal .undef,t)

def construct (withOther : Bool) (body : Body) :=
  FunctionNew.Base.construct deny (assign body) 0 constructorId 2 (prepare withOther)

theorem constructed_iff {withOther body out} :
    construct withOther body = some out ↔
    FunctionNew.Base.Constructed deny (assign body) 0 constructorId 2 (prepare withOther) out :=
  FunctionNew.Base.construct_iff

def createdId (withOther : Bool) := if withOther then 9 else 8
def receiverObject : Object := {prototype := some protoId}

def before (other : Bool) := ((prepare other).allocate receiverObject).2

def finished (other : Bool) (body : Body) : Store :=
  let owner : Home := ⟨.object (createdId other),some constructorId⟩
  let i := createdId other + 1
  let h := save ((before other).allocate arrow).2 i (closure owner body)
  h.setNode (createdId other) (receiverObject.put (key "af") (.fresh (.object i)))

theorem constructed (other : Bool) (body : Body) :
    construct other body = some (.normal (.object (createdId other)),finished other body) ∧
    Stored (before other) (createdId other) (some constructorId) body (finished other body) := by
  cases other <;> exact ⟨rfl,stored_iff.mp rfl⟩

theorem retained (other : Bool) (body : Body) :
    let i := createdId other
    let h := finished other body
    h.node i = some (receiverObject.put (key "af") (.fresh (.object (i+1)))) ∧
    h.node (i+1) = some arrow ∧
    h.extra.stored = some (i+1,closure ⟨.object i,some constructorId⟩ body) ∧
    Objects.Get deny h i (key "af") (.object i) 3 (.normal (.object (i+1)),h) := by
  cases other <;> exact ⟨rfl,rfl,rfl,Objects.get_iff.mpr rfl⟩

end JsProof.Test262.ArrowCapture
