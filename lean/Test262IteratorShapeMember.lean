import Test262IteratorShapeNewTarget

/-!
Resolve the constructor expression, evaluate the argument list, then
apply IsConstructor. A missing method on a class constructor returns
undefined. A function read from the generator prototype chain is present
but is not constructible. These two TypeErrors have separate derivations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorStream (Env)

structure State where
  heap : Memory := initial
  generator : Bool := false
  iter : Option ObjectId := none
  cls : Option ObjectId := none

def generate (h : Memory) := IteratorStream.create h IteratorStream.finiteProto []

def declareGenerator (s : State) (iter : Bool) : Option State := do
  guard (!s.generator)
  if iter then
    let (.object id,h) := generate s.heap | none
    return {s with heap := h,generator := true,iter := some id}
  else return {s with generator := true}

def receiver (s : State) : Base → Option (ObjectId × Memory)
  | .prototype => do return (← readPrototype s.heap iterCtor,s.heap)
  | .global => some (iterCtor,s.heap)
  | .generator => do return (← s.iter,s.heap)
  | .inherited => derive s.heap

/-- The anonymous class expression inherits Iterator.from. It does not
inherit any of Iterator.prototype's eleven methods on its constructor. -/
theorem inherited (m : Method) :
    let (i,h) := makeClass initial ⟨iterCtor,some iterProto⟩
    Get (IteratorStream.call ordinary) h i (key "from") (.object i)
      h.nodes.length (.normal (.object fromId),h) ∧
    Get (IteratorStream.call ordinary) h i (key m.label) (.object i)
      h.nodes.length (.normal .undef,h) := by
  refine ⟨IteratorPlan.static_get rfl _,get_iff.mpr ?_⟩
  cases m <;> rfl

def evaluate (declared : Bool) (h : Memory) : Arguments → Option (List V × Memory)
  | .empty => some ([],h)
  | .limit n => some ([.primitive (.number n)],h)
  | .arrow _ seed =>
    let (i,t) := h.allocate ordinaryFunction
    some (.object i::seed.toList.map Value.primitive,t)
  | .generate => do
    guard declared
    let (v,t) := generate h
    return ([v],t)

def reject (e : Entry) : V → Option Unit
  | .primitive .undef => some ()
  | .object i => guard (decide (i = e.id) && !Constructors.isConstructor (.method e.description))
  | _ => none

inductive Rejected (e : Entry) : V → Prop where
  | missing : Rejected e .undef
  | method : ¬ Constructors.Constructible (.method e.description) → Rejected e (.object e.id)

theorem reject_iff {e v} : reject e v = some () ↔ Rejected e v := by
  constructor
  · intro ok
    cases v with
    | primitive d =>
      cases d <;> try cases ok
      exact .missing
    | object i =>
      obtain ⟨same,_⟩ := Bool.and_eq_true_iff.mp (guarded ok)
      have eq : i = e.id := of_decide_eq_true same
      rw [eq]
      exact .method (Constructors.method_not_constructor _)
    | symbol => cases ok
  · intro ok
    cases ok with
    | missing => rfl
    | method =>
      rw [reject,decide_eq_true (rfl : e.id = e.id)]
      rfl

def attempt (s : State) (b : Base) (e : Entry) (a : Arguments) : Option Memory := do
  let (i,h) ← receiver s b
  let (.normal v,t) ← get (IteratorStream.call ordinary) h i (key e.name) (.object i)
    h.nodes.length | none
  guard (!(data t).invalid)
  let (_,z) ← evaluate s.generator t a
  let _ ← reject e v
  return z

def Attempt (s : State) (b : Base) (e : Entry) (a : Arguments) (z : Memory) :=
  ∃ i h v t args, receiver s b = some (i,h) ∧
    Get (IteratorStream.call ordinary) h i (key e.name) (.object i) h.nodes.length (.normal v,t) ∧
    (data t).invalid = false ∧ evaluate s.generator t a = some (args,z) ∧ Rejected e v

theorem attempt_iff {s b e a z} : attempt s b e a = some z ↔ Attempt s b e a z := by
  constructor
  · intro ok
    obtain ⟨⟨i,h⟩,made,rest⟩ := unpack ok
    obtain ⟨⟨exit,t⟩,got,rest⟩ := unpack rest
    cases exit with
    | normal v =>
      obtain ⟨_,valid,rest⟩ := unpack rest
      obtain ⟨⟨args,u⟩,eval,rest⟩ := unpack rest
      obtain ⟨⟨⟩,rejected,eq⟩ := unpack rest
      cases eq
      exact ⟨i,h,v,t,args,made,get_iff.mpr got,IteratorTrace.false_of_guard valid,
        eval,reject_iff.mp rejected⟩
    | _ => cases rest
  · rintro ⟨i,h,v,t,args,made,got,valid,eval,rejected⟩
    have good : (guard (!(data t).invalid) : Option Unit) = some () := by rw [valid];rfl
    exact repack made (repack (get_iff.mp got) (repack good
      (repack eval (repack (reject_iff.mpr rejected) rfl))))
end JsProof.Test262.IteratorShape
