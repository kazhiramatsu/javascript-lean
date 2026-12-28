import Test262RegExpPartsObserve

/-! Thread the completed heap through repeated calls. Every literal
is fresh and each evaluated argument is obtained from the actual
binding or literal before entering the split algorithm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpParts
open Objects
open StringScripts (World)
open StringCast (Registry Fields Frame load Initialized initialized)
open RegExpProtocol (Slot Operand prepare Prepared prepared Evaluated evaluated)

structure Row where
  target : Target
  subject : Operand
  limit : Operand
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  fields : Option Fields
  rows : List Row
  deriving Lean.ToExpr

def begin : Option Fields → Option (Slot × Frame)
  | none => some (none,⟨RegExpItems.initial,[]⟩)
  | some fields => do
    let (v,x) ← load ⟨RegExpItems.initial,[]⟩ (.object fields)
    return (some v,x)

inductive Began : Option Fields → Slot → Frame → Prop where
  | empty : Began none none ⟨RegExpItems.initial,[]⟩
  | localObject : Initialized ⟨RegExpItems.initial,[]⟩ (.object fields) v x →
      Began (some fields) (some v) x

theorem began (ok : begin fields = some (slot,x)) : Began fields slot x := by
  cases fields with
  | none => cases ok;exact .empty
  | some fields =>
    rw [begin] at ok
    obtain ⟨⟨v,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .localObject (initialized made)

def step (slot : Slot) (ms : Registry) (h : World) (p : Row) : Option World := do
  let (src,v,t) ← prepare .split slot h p.target.base
  let arg ← Operand.eval t slot p.subject
  let limit ← Operand.eval t slot p.limit
  let out ← RegExpSplit.run (ops src p.target.source ms) t v arg limit
  inspect p.expected out

def Step (slot : Slot) (ms : Registry) (h : World) (p : Row) (u : World) :=
  ∃ src v t arg limit out, Prepared .split slot h p.target.base src v t ∧
    Evaluated t slot p.subject arg ∧ Evaluated t slot p.limit limit ∧
    RegExpSplit.Applied (ops src p.target.source ms) t v arg limit out ∧ Observed p.expected out u

theorem stepped (ok : step slot ms h p = some u) : Step slot ms h p u := by
  obtain ⟨⟨src,v,t⟩,pre,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨arg,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨limit,next,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,hit,done⟩ := Assign.bind_some_iff.mp rest
  have ran := RegExpSplit.run_iff.mp hit
  exact ⟨src,v,t,arg,limit,out,prepared pre,evaluated first,evaluated next,ran,observed rfl ran done⟩

def runRows (slot : Slot) (ms : Registry) :
    World → List Row → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← step slot ms h r
    runRows slot ms t rest

inductive Executed (slot : Slot) (ms : Registry) :
    World → List Row → World → Prop where
  | nil : Executed slot ms h [] h
  | cons : Step slot ms h r t → Executed slot ms t rest u →
      Executed slot ms h (r :: rest) u

theorem executed (ok : runRows slot ms h rows = some u) :
    Executed slot ms h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [runRows] at ok
    obtain ⟨t,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih next)

def check (p : Program) : Bool :=
  match begin p.fields with
  | none => false
  | some (slot,x) => (runRows slot x.methods x.heap p.rows).isSome

def Verified (p : Program) :=
  ∃ slot x t, Began p.fields slot x ∧ Executed slot x.methods x.heap p.rows t

theorem verified (ok : check p = true) :
    Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next slot x ready =>
    cases hit : runRows slot x.methods x.heap p.rows with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨slot,x,t,began ready,executed hit⟩

end JsProof.Test262.RegExpParts
