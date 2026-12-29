import Test262IteratorProposalNoCoerce

/-! A fresh iterator with a throwing next getter and a return method
setting a closed flag. An object with valueOf or toString additionally
has an active conversion witness. Handler and local identities persist
for a shared iterator, while each wrapper call allocates a new one. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalSkipped
open Objects
open IteratorProposalGenerator (Cell Memory invalid home rangeId)
open IteratorPlan (iterProto)
open IteratorTrace (root)
open IteratorShape (ordinaryFunction)
open GeneratorMeta (key V)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

structure Receiver where
  self : ObjectId
  getter : ObjectId
  close : ObjectId

def testError := home.nodes.length

def initial : Memory := ⟨home.nodes ++ [{prototype := some root}],{}⟩

def reset (h : Memory) : Memory :=
  {h with extra := {h.extra with closed := 0}}

def literal (getter close : ObjectId) : Object :=
  {prototype := some iterProto,properties := [
    (nextKey,.accessor (some getter) none true true),
    (returnKey,.fresh (.object close))]}

def fresh (h : Memory) : Receiver × Memory :=
  let (getter,t) := (reset h).allocate ordinaryFunction
  let (close,g) := t.allocate ordinaryFunction
  let (self,u) := g.allocate (literal getter close)
  (⟨self,getter,close⟩,u)

theorem made (h : Memory) :
    let (r,t) := fresh h
    h.node r.self = none ∧ t.node r.self = some (literal r.getter r.close) ∧ t.extra.closed = 0 := by
  refine ⟨?_,Heap.node_allocate _ _,rfl⟩
  change h.node ((h.nodes ++ [ordinaryFunction]) ++ [ordinaryFunction]).length = none
  cases found : h.node ((h.nodes ++ [ordinaryFunction]) ++ [ordinaryFunction]).length with
  | none => rfl
  | some o =>
    have lt := Heap.node_lt found
    rw [List.length_append,List.length_append] at lt
    exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) lt)

def close (h : Memory) : Outcome Cell V :=
  let t := {h with extra := {h.extra with closed := 1}}
  let (i,u) := t.allocate {prototype := some root}
  (.normal (.object i),u)

def access (h : Memory) : Outcome Cell V :=
  let (i,t) := h.allocate {prototype := some testError}
  (.throwValue (.object i),t)

def calls (r : Receiver) : Calls Cell := fun fn self args h =>
  if fn = r.close ∧ self = .object r.self ∧ args = [] then close h
  else if fn = r.getter ∧ self = .object r.self ∧ args = [] then access h
  else match h.extra.conversion with
    | some a =>
      if fn = a.method ∧ self = .object a.self ∧ args = [] then
        (.normal a.reply,{h with extra := {h.extra with converted := true}})
      else invalid h
    | none => invalid h

def context (r : Receiver) : Iteration.Guard.Context Cell :=
  let callable := fun (h : Memory) f =>
    f == r.close || f == r.getter || h.extra.conversion.any (fun a => a.method == f)
  {IteratorProposalGenerator.context r.self with hooks := ⟨calls r,callable⟩}

theorem closes (h : Memory) (r : Receiver) :
    (calls r r.close (.object r.self) [] h).2.extra.closed = 1 := by
  rw [calls,ite_eq_left ⟨rfl,rfl,rfl⟩]; rfl

theorem converts {h : Memory} {a : IteratorProposalGenerator.Activation} {r : Receiver}
    (active : h.extra.conversion = some a) (other : a.self ≠ r.self) :
    (calls r a.method (.object a.self) [] h).2.extra.converted = true := by
  have different : Objects.Value.object a.self ≠ .object r.self :=
    fun eq => other (Objects.Value.object.inj eq)
  rw [calls,ite_eq_right (fun yes => different yes.2.1),
    ite_eq_right (fun yes => different yes.2.1),active]
  dsimp only
  rw [ite_eq_left ⟨rfl,rfl,rfl⟩]

end JsProof.Test262.IteratorProposalSkipped
