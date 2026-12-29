import Test262IteratorMappedRealm

/-! Source calls, mapper functions and the single optional inner map.
Each mapper has its own identity. Only the outer helper may directly
resume an inner helper. No helper forwards arguments to source next. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMapped
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Cell Memory Response stuck allocate data)
open IteratorPlan (staticRead static_get)
open IteratorResult (valueKey)
open Compound.ArithmeticNumber (product sum)
open IteratorInputs (callback userNext)
open Assignment.Closing (Hooks)

inductive Action where
  | identity
  | constant (n : Nat)
  | multiply (left : Bool) (n : Nat)
  | add (left : Bool) (n : Nat)
  deriving Repr, Lean.ToExpr

def eval (x : Number) : Action → Option Number
  | .identity => some x
  | .constant n => some (.ofNat n)
  | .multiply true n => product (.ofNat n) x
  | .multiply false n => product x (.ofNat n)
  | .add true n => sum (.ofNat n) x
  | .add false n => sum x (.ofNat n)

def mapped (h : Memory) (a : Action) : V → List V → Option Response
  | .primitive .undef,[.primitive (.number x),.primitive (.number _)] => do
    let y ← eval x a
    return (.normal (.primitive (.number y)),h)
  | _,_ => none

def counter (h : Memory) (i n : Nat) (args : List V) : Option Response := do
  guard (IteratorLive.arityOK args (some 0))
  let .primitive (.number x) ← staticRead h i valueKey | none
  if x.lt (.ofNat n) then
    let .primitive (.number old) ← staticRead h i valueKey | none
    let inc ← sum old (.ofNat 1)
    let t ← IteratorLive.write h i valueKey (.primitive (.number inc))
    return allocate t (IteratorFrom.result ⟨false,.number old⟩)
  else return allocate h (IteratorFrom.result ⟨true,.undef⟩)

inductive Counted (h : Memory) (i n : Nat) : Response → Prop where
  | stop : Read h i valueKey (.primitive (.number x)) → x.lt (.ofNat n) = false →
      Counted h i n (allocate h (IteratorFrom.result ⟨true,.undef⟩))
  | more : Read h i valueKey (.primitive (.number x)) → x.lt (.ofNat n) = true →
      Read h i valueKey (.primitive (.number old)) → sum old (.ofNat 1) = some inc →
      Objects.Set IteratorTrace.call h i valueKey (.primitive (.number inc)) (.object i)
        h.nodes.length (.normal true,t) →
      Counted h i n (allocate t (IteratorFrom.result ⟨false,.number old⟩))

theorem counted {h i n args out} (ok : counter h i n args = some out) :
    ArrayCallback.indexValue args.length = ArrayCallback.indexValue 0 ∧ Counted h i n out := by
  obtain ⟨_,arity,rest⟩ := Assign.bind_some_iff.mp ok
  refine ⟨IteratorLive.arguments_length (guarded arity),?_⟩
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    split at rest
    next more =>
      obtain ⟨_,again,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next =>
        obtain ⟨_,sum,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨_,put,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        exact .more (static_get read) more (static_get again) sum (IteratorLive.written put)
      · cases rest
    next done =>
      cases rest
      exact .stop (static_get read) (Bool.eq_false_iff.mpr done)
  · cases rest

structure Functions where
  base : Base
  first : Action
  second : Option Action
  deriving Repr, Lean.ToExpr

def sourceCall (b : Base) (h : Memory) (fn : ObjectId) (self : V) (args : List V) :
    Option Response := do
  guard (decide (self = .object b.source ∧ args = []))
  match b.limit with
  | none =>
    guard (decide (fn = IteratorStream.arrayNext))
    advance b.source h
  | some n =>
    guard (decide (fn = userNext))
    counter h b.source n args

theorem empty_arguments {b h fn self args out} (ok : sourceCall b h fn self args = some out) :
    self = .object b.source ∧ args = [] := by
  obtain ⟨_,test,_⟩ := Assign.bind_some_iff.mp ok
  exact of_decide_eq_true (guarded test)

def call (f : Functions) (h : Memory) (fn : ObjectId) (self : V) (args : List V) :
    Option Response := do
  if fn = callback then return ← mapped h f.first self args
  if fn = mapperId then return ← mapped h (← f.second) self args
  sourceCall f.base h fn self args

def direct (f : Functions) : Calls Cell := fun fn self args h =>
  (call f h fn self args).getD (stuck h)

def callable (h : Memory) (fn : ObjectId) := fn == mapperId || IteratorInputs.hooks.callable h fn

def innerHooks (f : Functions) : Hooks Cell := ⟨direct f,callable⟩

def calls (f : Functions) (inner : ObjectId) : Calls Cell := fun fn self args h =>
  if fn = IteratorTrace.nextFn then
    if self = .object inner ∧ args = [] then
      IteratorStream.completed h (IteratorTrace.dispatch (innerHooks f) h inner .next)
    else stuck h
  else direct f fn self args h

def hooks (f : Functions) (inner : ObjectId) : Hooks Cell := ⟨calls f inner,callable⟩

theorem chained {f inner self args h}
    (valid : (data (calls f inner IteratorTrace.nextFn self args h).2).invalid = false) :
    self = .object inner ∧ args = [] ∧ IteratorTrace.Dispatched (innerHooks f) h inner .next
      (calls f inner IteratorTrace.nextFn self args h) := by
  rw [calls,ite_eq_left rfl] at valid ⊢
  split
  next eq =>
    rw [ite_eq_left eq] at valid
    exact ⟨eq.1,eq.2,IteratorTrace.dispatch_iff.mp (IteratorStream.complete_ok valid)⟩
  next ne => rw [ite_eq_right ne] at valid; cases valid

end JsProof.Test262.IteratorMapped
