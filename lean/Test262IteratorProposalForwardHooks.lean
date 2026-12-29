import Test262IteratorProposalForwardClass

/-! The generator is allocated once in the getter. Keep the private
binding in the closure table and record every invocation, including
the last call that returns done=true. This fragment never aliases a
second getter result or projects function metadata. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalForward
open Objects
open Values (Datum)
open IteratorTrace (Cell Memory Response data save stuck)
open IteratorProposalSteps (event history fail closeFn accessFn)
open IteratorProposalClosing (readAt)
open IteratorPlan (staticRead static_get)
open IteratorStream (finiteProto)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (nextKey)

def create (xs : List Datum) (h : Memory) : Response :=
  let h := event h "get"
  let (_,t) := IteratorStream.create h finiteProto xs
  let (fn,z) := t.allocate ordinaryFunction
  (.normal (.object fn),save z {(data z) with classes :=
    [("closure",fn),("generator",h.nodes.length)]})

theorem allocated (xs : List Datum) (h : Memory) :
    ∃ fn g t u, create xs h = (.normal (.object fn),u) ∧
      IteratorStream.create (event h "get") finiteProto xs = (.object g,t) ∧
      h.node g = none ∧ t.node g = some {prototype := some finiteProto} ∧
      (data u).sequences.lookup g = some xs ∧
      t.node fn = none ∧ u.node fn = some ordinaryFunction ∧
      (data u).classes = [("closure",fn),("generator",g)] ∧
      history u = "get"::history h := by
  let x := event h "get"
  let g := x.nodes.length
  let t := (IteratorStream.create x finiteProto xs).2
  have started : IteratorStream.create x finiteProto xs = (.object g,t) := rfl
  obtain ⟨j,eq,fresh,node,seq⟩ := IteratorStream.created started
  cases eq
  exact ⟨_,_,_,_,rfl,started,fresh,node,seq,t.allocate_fresh ordinaryFunction,t.node_allocate _,rfl,rfl⟩

def advance (h : Memory) (g : ObjectId) : Response :=
  let t := event h "call"
  if staticRead t g nextKey = some (.object IteratorStream.advanceFn) then
    IteratorStream.resume t g false .next
  else stuck t

theorem forwarded {h : Memory} {g : ObjectId} {xs : List Datum} {o : Object}
    (lookup : staticRead (event h "call") g nextKey = some (.object IteratorStream.advanceFn))
    (node : h.node g = some o) (proto : o.prototype = some finiteProto)
    (rest : (data h).sequences.lookup g = some xs) :
    readAt (event h "call") nextKey g IteratorStream.advanceFn ∧
    advance h g = IteratorStream.series (event h "call") g .next xs := by
  refine ⟨static_get lookup,?_⟩
  unfold advance
  dsimp only
  rw [ite_eq_left lookup]
  exact IteratorStream.finite (h := event h "call") node proto rest .next

def closure (h : Memory) (f : ObjectId) : Option ObjectId :=
  match (data h).classes with
  | [("closure",fn),("generator",g)] => if f = fn then some g else none
  | _ => none

def hooks (xs : List Datum) (src : ObjectId) : Assignment.Closing.Hooks Cell where
  callable h f := f == accessFn || f == closeFn || (closure h f).isSome
  call f self args h :=
    if self = .object src ∧ args = [] then
      if f = accessFn then create xs h
      else if f = closeFn then fail (event h "return") .harness
      else match closure h f with
        | some g => advance h g
        | none => stuck h
    else stuck h

theorem poison (xs : List Datum) (src : ObjectId) (h : Memory) :
    ∃ e u, (hooks xs src).call closeFn (.object src) [] h = (.throwValue e,u) ∧
      history u = "return"::history h := by
  unfold hooks
  dsimp only
  rw [ite_eq_left ⟨rfl,rfl⟩]
  exact ⟨_,_,rfl,rfl⟩

end JsProof.Test262.IteratorProposalForward
