import Test262IteratorQuotaRealm

/-! Prefix increment returns the newly stored number. No invocation of
the return method is assumed. It is reachable only if IteratorClose
looks it up and calls it with the original iterator and no arguments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorQuota
open Objects Values
open GeneratorMeta (V)
open IteratorTrace (Memory Cell Response data allocate stuck)
open IteratorPlan (Method staticRead static_get)
open IteratorInputs (userNext callback)
open IteratorClosure (userReturn on closedKey)
open IteratorResult (doneKey)
open Compound.ArithmeticNumber (sum remainder)

inductive Action where
  | drop (n : Nat)
  | take (n : Nat)
  | map
  | flatMap (divisor : Option Nat)
  deriving Repr, Lean.ToExpr

def Action.method : Action → Method
  | .drop _ => .drop
  | .take _ => .take
  | .map => .map
  | .flatMap _ => .flatMap

def Action.argument : Action → V
  | .drop n | .take n => number n
  | _ => .object callback

def increment (h : Memory) (i : ObjectId) (n : Nat) : Option Response := do
  let .primitive (.number x) ← staticRead h i counterKey | none
  let y ← sum x (.ofNat 1)
  let (.normal true,t) ← Objects.set IteratorTrace.call h i counterKey
    (.primitive (.number y)) (.object i) h.nodes.length | none
  return allocate t (IteratorFrom.result ⟨y.ge (.ofNat n),.undef⟩)

theorem incremented {h i n out} (ok : increment h i n = some out) :
    ∃ x y t, Get IteratorTrace.call h i counterKey (.object i) h.nodes.length
      (.normal (.primitive (.number x)),h) ∧ sum x (.ofNat 1) = some y ∧
      Objects.Set IteratorTrace.call h i counterKey (.primitive (.number y)) (.object i)
        h.nodes.length (.normal true,t) ∧
      out = allocate t (IteratorFrom.result ⟨y.ge (.ofNat n),.undef⟩) := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,added,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,set,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      exact ⟨_,_,_,static_get read _,added,set_iff.mpr set,(Option.some.inj rest).symm⟩
    · cases rest
  · cases rest

def doneResult (parameter : Bool) : Object :=
  if parameter then IteratorFrom.result ⟨true,.undef⟩
  else {prototype := some IteratorTrace.root, properties := [(doneKey,.fresh (on true))]}

def finish (h : Memory) (i : ObjectId) (c : Closing) : Option Response := do
  let (.normal true,t) ← IteratorClosure.write h i c.field.write | none
  return allocate t (doneResult c.parameter)

theorem finished {h i c out} (ok : finish h i c = some out) :
    ∃ t, Objects.Set IteratorTrace.call h i closedKey (on c.field.write) (.object i)
      h.nodes.length (.normal true,t) ∧ out = allocate t (doneResult c.parameter) := by
  obtain ⟨_,put,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    exact ⟨_,set_iff.mpr put,(Option.some.inj rest).symm⟩
  · cases rest

def respond (h : Memory) (i : ObjectId) : Body → Option Response
  | .constant done v => some (allocate h (IteratorFrom.result ⟨done,v⟩))
  | .count _ hi => increment h i hi

def apply (h : Memory) (v : V) : Action → Option Response
  | .map => some (.normal v,h)
  | .flatMap none => some (IteratorTrace.array h [])
  | .flatMap (some n) => do
    let .primitive (.number x) := v | none
    let r ← remainder x (.ofNat n)
    return IteratorTrace.array h (if r.truth then [] else [some v])
  | _ => none

theorem selected {h x n out} (ok : apply h (.primitive (.number x)) (.flatMap (some n)) = some out) :
    ∃ r, remainder x (.ofNat n) = some r ∧
      out = IteratorTrace.array h (if r.truth then [] else [some (.primitive (.number x))]) := by
  rw [apply] at ok
  obtain ⟨r,got,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨r,got,(Option.some.inj done).symm⟩

structure Plan where
  input : Source
  op : Action
  deriving Repr, Lean.ToExpr

def call (p : Plan) (i : ObjectId) : Calls Cell := fun fn self args h =>
  if fn = callback then
    match self,args with
    | .primitive .undef,[v,.primitive (.number _)] => (apply h v p.op).getD (stuck h)
    | _,_ => stuck h
  else if fn = userNext then
    match p.input with
    | .custom b _ => if self = .object i ∧ args = [] then (respond h i b).getD (stuck h) else stuck h
    | _ => stuck h
  else if fn = userReturn then
    match p.input with
    | .custom _ (some c) =>
      if self = .object i ∧ args = [] then (finish h i c).getD (stuck h) else stuck h
    | _ => stuck h
  else IteratorInputs.hooks.call fn self args h

def hooks (p : Plan) (i : ObjectId) : Assignment.Closing.Hooks Cell :=
  ⟨call p i,fun h j => j == userReturn || IteratorInputs.hooks.callable h j⟩

def context (p : Plan) (i : ObjectId) := {IteratorInputs.context with hooks := hooks p i}

def Closed (h : Memory) (i : ObjectId) (c : Closing) (out : Response) :=
  ∃ t, Objects.Set IteratorTrace.call h i closedKey (on c.field.write) (.object i)
    h.nodes.length (.normal true,t) ∧ out = allocate t (doneResult c.parameter)

theorem close_receiver {i b c method self args h}
    (valid : (data (call ⟨.custom b (some c),method⟩ i userReturn self args h).2).invalid = false) :
    self = .object i ∧ args = [] ∧
    Closed h i c (call ⟨.custom b (some c),method⟩ i userReturn self args h) := by
  let output := if self = .object i ∧ args = [] then (finish h i c).getD (stuck h) else stuck h
  change (data output.2).invalid = false at valid
  change self = .object i ∧ args = [] ∧ Closed h i c output
  dsimp only [output] at valid ⊢
  split
  next eq =>
    rw [ite_eq_left eq] at valid
    cases ran : finish h i c with
    | none => rw [ran] at valid; cases valid
    | some out => exact ⟨eq.1,eq.2,finished ran⟩
  next ne => rw [ite_eq_right ne] at valid; cases valid

end JsProof.Test262.IteratorQuota
