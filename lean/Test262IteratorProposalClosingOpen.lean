import Test262IteratorProposalClosingRealm

/-! Construction and method capture occur anew on each evaluation.
The new helper starts suspended, even when its predecessor completed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalClosing
open Objects
open IteratorTrace (Memory Registers helperProto)
open IteratorProposal (Method)
open IteratorPlan (staticRead static_get)
open IteratorProposalFirst (isLazy)
open IteratorProposalValidation (request)
open IteratorProposalSequence (value)
open Iteration.Proposal (Cursor Plan validate beginAt start Started start_iff)
open GeneratorMeta (key V guarded)

structure Frame where
  helper : ObjectId
  source : ObjectId
  record : Iteration.Record
  saved : Option Cursor

def readAt (h : Memory) (k : Key) (i j : ObjectId) :=
  ∀ op : Calls IteratorTrace.Cell,
    Get op h i k (.object i) h.nodes.length (.normal (.object j),h)

structure Invocation where
  method : Method
  width : Nat
  deriving Repr, Lean.ToExpr

def Invocation.args (a : Invocation) := request a.method (value a.width) .undef

def create (i : ObjectId) (h : Memory) (p : Plan) (r : Iteration.Record) : Frame × Memory :=
  let (j,t) := h.allocate {prototype := some helperProto}
  (⟨j,i,r,some (beginAt p)⟩,Iteration.Helper.phase t .suspendedStart)

def invoke (b : Body) (i : ObjectId) (h : Memory) (a : Invocation) : Option (Frame × Memory) := do
  guard (decide (staticRead h i (key a.method.name) = some (.object a.method.id)))
  let .accept p := validate a.args | none
  guard (isLazy p)
  let (.normal (_,r),u) ← start (context b i) h a.args (.object i) | none
  return create i u p r

def Invoked (b : Body) (i : ObjectId) (h : Memory) (a : Invocation) (f : Frame) (t : Memory) :=
  readAt h (key a.method.name) i a.method.id ∧
  ∃ p k r u, validate a.args = .accept p ∧ isLazy p = true ∧
    Started (context b i) h a.args (.object i) (.normal (k,r),u) ∧
    u.node f.helper = none ∧ t.node f.helper = some {prototype := some helperProto} ∧
    t.extra.phase = .suspendedStart ∧ create i u p r = (f,t)

theorem invoked {b i h a f t} (ok : invoke b i h a = some (f,t)) : Invoked b i h a f t := by
  unfold invoke at ok
  obtain ⟨_,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases val : validate a.args with
  | reject => rw [val] at ok; cases ok
  | accept p =>
    rw [val] at ok
    obtain ⟨_,lazy,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨answer,u⟩,started,ok⟩ := Assign.bind_some_iff.mp ok
    cases answer with
    | normal pair =>
      obtain ⟨l,r⟩ := pair
      cases ok
      exact ⟨static_get (of_decide_eq_true (guarded got)),p,l,r,u,val,guarded lazy,
        start_iff.mp started,u.allocate_fresh {prototype := some helperProto},u.node_allocate _,rfl,rfl⟩
    | _ => cases ok

def begin (b : Body) (cls : ObjectId) (h : Memory) (a : Invocation) : Option (Frame × Memory) := do
  let (.normal (.object i),s) ← IteratorShape.construct h (some cls) | none
  invoke b i s a

def Began (b : Body) (cls : ObjectId) (h : Memory) (a : Invocation) (f : Frame) (t : Memory) :=
  ∃ i s, IteratorShape.construct h (some cls) = some (.normal (.object i),s) ∧
    h.node i = none ∧ Invoked b i s a f t

theorem began {b cls h a f t} (ok : begin b cls h a = some (f,t)) : Began b cls h a f t := by
  unfold begin at ok
  obtain ⟨⟨answer,s⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  cases answer with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,_,_,_,_,fresh,_⟩ := IteratorShape.fresh made
      exact ⟨i,s,made,fresh,invoked ok⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.IteratorProposalClosing
