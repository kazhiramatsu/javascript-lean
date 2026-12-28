import Test262RelationBrandClass
import Test262RelationBrandIterator

/-!
Only the private method and getter bodies contain increments. Their execution is excluded by the membership operation, and all successful transitions preserve arbitrary initial counters. Calling the synchronous function named await returns the saved binding and does not queue a job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

structure Counters where
  single : Nat := 0
  parent : Nat := 0
  child : Nat := 0
  deriving Repr, DecidableEq

def Counters.read (c : Counters) : Counter → Nat
  | .single => c.single
  | .parent => c.parent
  | .child => c.child

structure World where
  heap : Store
  counts : Counters := {}
  value : Option ObjectId := none

def assign (w : World) (receiver : ObjectId) := {w with value := some receiver}

def named (w : World) (_ignored : Datum) : Option ObjectId := w.value

theorem assignment (w : World) (receiver : ObjectId) (arg : Datum) :
    named (assign w receiver) arg = some receiver := rfl

def ordinary (form : Form) (gate : Gate) (w : World) (src : Source) :
    Option (Bool × World) := do
  let (receiver,s) ← make w.heap src
  let next := {w with heap := s}
  match form with
  | .ordinaryAwait => do
    let t := assign next receiver
    let v ← named t .null
    pure (← membership t.heap v gate,t)
  | .ordinaryYield => do
    let t := assign next receiver
    let v ← t.value
    pure (← membership t.heap v gate,t)
  | _ => pure (← membership s receiver gate,next)

def after (form : Form) (w : World) (receiver : ObjectId) (s : Store) :=
  let ready := {w with heap := s}
  match form with
  | .ordinaryAwait | .ordinaryYield => assign ready receiver
  | _ => ready

def Ordinary (form : Form) (gate : Gate) (w : World) (src : Source) (b : Bool) (t : World) :=
  ∃ id s, Made w.heap src id s ∧ Checked s id gate b ∧ t = after form w id s

theorem ordinary_eq (form gate w src) :
    ordinary form gate w src = (make w.heap src).bind fun pair =>
      (membership pair.2 pair.1 gate).bind fun b => some (b,after form w pair.1 pair.2) := by
  cases form <;> rfl

theorem ordinary_iff {form gate w src b t} :
    ordinary form gate w src = some (b,t) ↔ Ordinary form gate w src b t := by
  rw [ordinary_eq]
  constructor
  · intro ok
    obtain ⟨⟨id,s⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,result,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨_,_,make_iff.mp made,membership_iff.mp result,rfl⟩
  · rintro ⟨id,s,made,result,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨_,make_iff.mpr made,
        Assign.bind_some_iff.mpr ⟨_,membership_iff.mpr result,rfl⟩⟩

def answer (form : Form) (gate : Gate) (w : World) (src : Source) :
    Option (Bool × World) :=
  match form with
  | .iterator _ => do
    let (b,h) ← iterate w.heap gate src
    pure (b,{w with heap := h})
  | _ => ordinary form gate w src

def Answer (form : Form) (gate : Gate) (w : World) (src : Source) (b : Bool) (t : World) :=
  match form with
  | .iterator _ => ∃ s, Iterated w.heap gate src b s ∧ t = {w with heap := s}
  | _ => Ordinary form gate w src b t

theorem answer_iff {form gate w src b t} :
    answer form gate w src = some (b,t) ↔ Answer form gate w src b t := by
  cases form with
  | iterator =>
    constructor
    · intro ok
      obtain ⟨⟨v,h⟩,done,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact ⟨h,iterate_iff.mp done,rfl⟩
    · rintro ⟨s,ok,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,iterate_iff.mpr ok,rfl⟩
  | _ => simp only [answer,Answer]; exact ordinary_iff

theorem Answer.counters {form gate w src b t} (done : Answer form gate w src b t) :
    t.counts = w.counts := by
  cases form with
  | iterator => obtain ⟨_,_,rfl⟩ := done; rfl
  | _ => obtain ⟨_,_,_,_,rfl⟩ := done; rfl

def execute (form : Form) (gate : Gate) (w : World) : Probe → Option World
  | .answer src expected => do
    let (b,t) ← answer form gate w src
    guard (b = expected)
    pure t
  | .counter id n => if w.counts.read id = n then some w else none

def Executed (form : Form) (gate : Gate) (w : World) (p : Probe) (t : World) :=
  match p with
  | .answer src b => Answer form gate w src b t
  | .counter id n => w.counts.read id = n ∧ w = t

theorem execute_iff {form gate w p t} :
    execute form gate w p = some t ↔ Executed form gate w p t := by
  cases p with
  | answer src b =>
    constructor
    · intro ok
      obtain ⟨⟨result,after⟩,got,same⟩ := Assign.bind_some_iff.mp ok
      cases b <;> cases result <;> cases same <;> exact answer_iff.mp got
    · intro done
      refine Assign.bind_some_iff.mpr ⟨_,answer_iff.mpr done,?_⟩
      cases b <;> rfl
  | counter id n =>
    simp only [execute,Executed]
    by_cases ok : w.counts.read id = n
    · rw [ite_eq_left ok]
      exact ⟨fun e => ⟨ok,Option.some.inj e⟩,fun e => congrArg some e.2⟩
    · rw [ite_eq_right ok]
      exact ⟨fun e => (by cases e),fun e => False.elim (ok e.1)⟩

theorem Executed.counters {form gate w p t} (done : Executed form gate w p t) :
    t.counts = w.counts := by
  cases p with
  | answer => exact Answer.counters done
  | counter => exact congrArg World.counts done.2.symm

open ComputedAccess (Steps fold fold_iff)

theorem stable {form gate w ps t} (done : Steps (Executed form gate) w ps t) :
    t.counts = w.counts := by
  induction done with
  | done => rfl
  | next step _ ih => exact ih.trans step.counters

def run (p : Program) : Option World := do
  let (gate,h) ← setup p.form
  fold (execute p.form gate) {heap := h} p.probes

def Effects (p : Program) :=
  ∃ gate h t, setup p.form = some (gate,h) ∧
    Steps (Executed p.form gate) {heap := h} p.probes t ∧ t.counts = {}

def check (p : Program) := (run p).isSome

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases reached : run p with
    | none => rw [check,reached] at ok; cases ok
    | some t =>
      obtain ⟨⟨gate,h⟩,made,steps⟩ := Assign.bind_some_iff.mp reached
      have path := (fold_iff execute_iff).mp steps
      exact ⟨gate,h,t,made,path,stable path⟩
  · rintro ⟨gate,h,t,made,steps,_⟩
    have hit : run p = some t := Assign.bind_some_iff.mpr ⟨_,made,(fold_iff execute_iff).mpr steps⟩
    rw [check,hit]; rfl

end JsProof.Test262.RelationBrand
