import ObjectTypedTransfer

/-!
An unsupported primitive operation leaves the step undefined. It
cannot be mistaken for an abrupt JS completion. A position in the
transfer loop is part of the completion site.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Transfer
open Values

variable {S : Type}

def invoke (ops : Ops S) (h : Heap S) : {α : Type} → Operation α → Option (Outcome S α)
  | _,.get self key => get ops.calls h self key (.object self) h.nodes.length
  | _,.number x => ops.toNumber h x
  | _,.box x => ops.box h x
  | _,.put id k v => ops.put h id k v
  | _,.copy dst off src n => ops.copy h dst off src n

def resume {α : Type} (site : Phase) (ok : α → Frame) : Completion α → Frame
  | .normal x => ok x
  | .throwValue e => .stop site (.thrown e)
  | .typeError => .stop site .typeError

def perform (ops : Ops S) (h : Heap S) : Action → Option (Frame × Heap S)
  | .blocked => none
  | .jump q => some (q,h)
  | .perform op site k => do
    let (answer,t) ← invoke ops h op
    return (resume site k answer,t)

def tick (ctx : Context) (ops : Ops S) (h : Heap S) (p : Frame) :=
  perform ops h (action ctx ops h p)

structure End (S : Type) where
  phase : Phase
  status : Status
  heap : Heap S

def stopped : Frame → Option (Phase × Status)
  | .stop atOp status => some (atOp,status)
  | _ => none

def run (ctx : Context) (ops : Ops S) : Nat → Heap S → Frame → Option (End S)
  | 0,_,_ => none
  | n+1,h,p =>
    match stopped p with
    | some (site,status) => some ⟨site,status,h⟩
    | none => do
      let (q,t) ← tick ctx ops h p
      run ctx ops n t q

def Invoked (ops : Ops S) (h : Heap S) : {α : Type} → Operation α → Outcome S α → Prop
  | _,.get i k,out => Get ops.calls h i k (.object i) h.nodes.length out
  | _,.number v,out => ops.toNumber h v = some out
  | _,.box v,out => ops.box h v = some out
  | _,.put id k x,out => ops.put h id k x = some out
  | _,.copy dst off src n,out => ops.copy h dst off src n = some out

def Performed (ops : Ops S) (h t : Heap S) (q : Frame) : Action → Prop
  | .blocked => False
  | .jump p => q = p ∧ t = h
  | .perform op site k => ∃ status, Invoked ops h op (status,t) ∧ q = resume site k status


def Step (ctx : Context) (ops : Ops S) (h : Heap S) (p : Frame) (t : Heap S) (q : Frame) :=
  Performed ops h t q (action ctx ops h p)

inductive Runs (ctx : Context) (ops : Ops S) : Heap S → Frame → End S → Prop where
  | stop : Runs ctx ops h (.stop site exit) ⟨site,exit,h⟩
  | next : Step ctx ops h p t q → Runs ctx ops t q out → Runs ctx ops h p out

variable {ops : Ops S} {ctx : Context} {h t : Heap S} {p q : Frame} {out : End S}

theorem invoke_iff {α : Type} {op : Operation α} {answer : Outcome S α} :
    invoke ops h op = some answer ↔ Invoked ops h op answer := by
  cases op with
  | get => exact get_iff.symm
  | number | box | put | copy => exact Iff.rfl

theorem perform_iff {a : Action} : perform ops h a = some (q,t) ↔ Performed ops h t q a := by
  cases a with
  | blocked => exact ⟨(fun bad => by cases bad),False.elim⟩
  | jump =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | perform =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq;exact ⟨_,invoke_iff.mp did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr did,rfl⟩

theorem tick_iff : tick ctx ops h p = some (q,t) ↔ Step ctx ops h p t q := perform_iff

end JsProof.Objects.TypedArrays.Transfer
