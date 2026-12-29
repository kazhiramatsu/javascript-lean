import Test262TypedStaticGateRealm

/-!
The failing phase and complete ordered effects are checked separately
from the thrown class. A disabled mapper must leave the heap unchanged.
A custom throw records the single size argument before the constructor
fails. Immediate failure of the abstract typed-array constructor cannot
stand in for an exception thrown by the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)



def Call.before (c : Call) : List Event :=
  match c.method with
  | .from => [.openIt,.advance]
  | .ofItems => []

def Call.size (c : Call) : Nat :=
  match c.method with
  | .from => 0
  | .ofItems => if c.extra.isSome then 1 else 0

def predicted (p : Program) (c : Call) : Phase × List Event :=
  match p.ctor with
  | .detached _ | .concise => (.ctor,[])
  | .object => (.validate,c.before ++ [.custom [number c.size]])
  | .throwing => (.construct,c.before ++ [.custom [number c.size]])
  | .typed => match p.input with
    | .length => (.length,[.size])
    | .convert => (.length,[.convert])
    | .getIter => (.lookup,[.getIterator])
    | .openIt => (.openIt,[.openIt])
    | .next => (.pull .advance,[.openIt,.advance])
    | .read => (.pull .value,[.openIt,.advance,.read])
    | .count => (.mapper,[])
    | .empty => (.result,[])

def thrown (test : Bool) (out : End State) : Bool :=
  if test then
    match out.heap.extra.error with
    | none => false
    | some id => decide (out.status = .throwValue (.object id) ∧
        out.heap.node id = some errorObject)
  else decide (out.status = .typeError ∧ out.heap.extra.error = none)

def observed (p : Program) (h : Memory) (c : Call) (out : End State) :=
  decide (out.phase = (predicted p c).1 ∧ out.heap.extra.log = (predicted p c).2 ∧
    out.heap.extra.bad = false ∧ (p.input = .count → out.heap = h)) && thrown c.testError out

def evaluate (p : Program) (h : Memory) : List Call → Bool
  | [] => decide (p.expectedCount.getD h.extra.count = h.extra.count)
  | c::cs =>
    match run (c.context p) (ops p) 18 h .start with
    | none => false
    | some out => observed p h c out && evaluate p out.heap cs

def verify (p : Program) :=
  !p.calls.isEmpty && evaluate p (initial p.input) p.calls

def Threw (test : Bool) (out : End State) : Prop :=
  if test then
    ∃ id, out.heap.extra.error = some id ∧ out.status = .throwValue (.object id) ∧
      out.heap.node id = some errorObject
  else out.status = .typeError ∧ out.heap.extra.error = none

structure Checked (p : Program) (h : Memory) (c : Call) (out : End State) : Prop where
  resolved : c.method.Resolved p.input
  stages : Runs (c.context p) (ops p) h .start out
  phase : out.phase = (predicted p c).1
  effects : out.heap.extra.log = (predicted p c).2
  supported : out.heap.extra.bad = false
  skipped : p.input = .count → out.heap = h
  caught : Threw c.testError out

inductive Executed (p : Program) : Memory → List Call → Prop where
  | done : (∀ n, p.expectedCount = some n → h.extra.count = n) → Executed p h []
  | next : Checked p h c out → Executed p out.heap cs → Executed p h (c::cs)

def Run (p : Program) := Executed p (initial p.input) p.calls

def Expanded (p : Program) :=
  match p.family with
  | none => Run p
  | some family => ∀ flags : TypedArrayFamily.Features, flags.direct = [Factory.passthrough] ∧
      ∀ half, Visits (fun _ => Run p) (family.elements half)

structure Passed (p : Program) : Prop where
  nonempty : p.calls ≠ []
  result : Run p
  helpers : Expanded p

theorem throws_iff {test : Bool} {out : End State} : thrown test out = true ↔ Threw test out := by
  cases test with
  | false => exact decide_eq_true_iff
  | true =>
    rw [thrown,Threw,ite_eq_left rfl,ite_eq_left rfl]
    cases seen : out.heap.extra.error with
    | none =>
      constructor
      · intro impossible;cases impossible
      · rintro ⟨_,no,_⟩;cases no
    | some id =>
      constructor
      · intro ok
        exact ⟨id,rfl,of_decide_eq_true ok⟩
      · rintro ⟨_,same,ok⟩
        cases same
        exact decide_eq_true ok

theorem executed {p : Program} {h : Memory} {xs : List Call}
    (ok : evaluate p h xs = true) : Executed p h xs := by
  induction xs generalizing h with
  | nil =>
    rw [evaluate] at ok
    refine .done (fun n ref => ?_)
    have same := of_decide_eq_true ok
    rw [ref] at same
    exact same.symm
  | cons c cs ih =>
    rw [evaluate] at ok
    cases ran : run (c.context p) (ops p) 18 h .start <;> rw [ran] at ok
    · cases ok
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [observed,Bool.and_eq_true,decide_eq_true_eq,throws_iff] at yes
    obtain ⟨⟨site,trace,good,unchanged⟩,caught⟩ := yes
    exact .next ⟨resolved _ _,TypedArrays.Static.sound ran,site,trace,good,unchanged,caught⟩
      (ih more)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨someCall,yes⟩ := Bool.and_eq_true_iff.mp ok
  have proof : Run p := executed yes
  refine ⟨?_,proof,?_⟩
  · intro empty
    rw [empty] at someCall
    cases someCall
  · unfold Expanded
    cases p.family with
    | none => exact proof
    | some f => exact fun flags =>
        ⟨flags.only_passthrough,fun _ => TypedArrayFamily.visits_iff.mpr (fun _ _ => proof)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedStaticGate
