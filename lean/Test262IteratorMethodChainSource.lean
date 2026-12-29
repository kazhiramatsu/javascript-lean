import Test262IteratorRowsGridReplay

/-! The original method has a defaulted parameter and inspects the
actual arguments object. Each level of the chain calls the next
method of its own stored record without forwarding outer arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMethodChain
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Response data stuck allocate root)
open IteratorInputs (userNext)
open IteratorGuest (arrays)
open ArrayCallback (argumentRecord argument_length indexValue)
open Assignment.Closing (Hooks)

structure Program where
  value : Datum
  count : Nat
  methods : List IteratorPlan.Apply
  supplied : Datum
  expected : IteratorFrom.ObjectResult
  deriving Repr, Lean.ToExpr

def actual (args : List V) :=
  match (argumentRecord root args).own Assign.lengthKey with
  | some (.data v ..) => some v
  | _ => none

theorem actual_length (args : List V) : actual args = some (indexValue args.length) := by
  rw [actual,argument_length]

def source (p : Program) (i : ObjectId) (self : V) (args : List V) (h : Memory) : Response :=
  if self = .object i ∧ args = [] ∧ actual args = some (indexValue p.count) then
    allocate h (IteratorFrom.result ⟨false,p.value⟩)
  else stuck h

theorem default_used {p i self args h} (ok : (data (source p i self args h).2).invalid = false) :
    self = .object i ∧ args = [] ∧ indexValue args.length = indexValue p.count ∧
    source p i self args h = allocate h (IteratorFrom.result ⟨false,p.value⟩) := by
  unfold source at ok ⊢
  split
  next hit =>
    obtain ⟨a,b,c⟩ := hit
    rw [actual_length] at c
    exact ⟨a,b,Option.some.inj c,rfl⟩
  next bad => rw [ite_eq_right bad] at ok; cases ok

def base (p : Program) (i : ObjectId) : Hooks Cell :=
  ⟨fun fn self args h =>
      if fn = userNext then source p i self args h else arrays.call fn self args h,
   fun h fn => fn == userNext || arrays.callable h fn⟩

def forward (ops : Hooks Cell) (inner : ObjectId) (q : Iteration.Helper.Request)
    (self : V) (args : List V) (h : Memory) :=
  if self = .object inner ∧ args = [] then
    IteratorStream.completed h (IteratorTrace.dispatch ops h inner q)
  else stuck h

theorem forwarded {ops inner q self args h}
    (ok : (data (forward ops inner q self args h).2).invalid = false) :
    self = .object inner ∧ args = [] ∧
    IteratorTrace.Dispatched ops h inner q (forward ops inner q self args h) := by
  unfold forward at ok ⊢
  split
  next hit =>
    rw [ite_eq_left hit] at ok
    exact ⟨hit.1,hit.2,IteratorTrace.dispatch_iff.mp (IteratorStream.complete_ok ok)⟩
  next bad => rw [ite_eq_right bad] at ok; cases ok

def outer (ops : Hooks Cell) (inner : ObjectId) : Hooks Cell :=
  ⟨fun fn self args h =>
    if fn = IteratorTrace.nextFn then forward ops inner .next self args h
    else if fn = IteratorTrace.returnFn then forward ops inner .leave self args h
    else ops.call fn self args h,ops.callable⟩

end JsProof.Test262.IteratorMethodChain
