import Test262TypedCallbackLengthRead

/-!
Every array element event targets the canonical decimal index.
The installed length property is therefore never read by this trace.
The getter counter is shared by all constructors and retains its
initial value across the entire ordered helper run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)


def getterCount : List ArrayCallback.Event → Nat → Nat
  | [],n => n
  | x::xs,n =>
    getterCount xs (if Assign.indexKey x.index = lengthKey then n+1 else n)

theorem untouched {events : List ArrayCallback.Event}
    (inside : ∀ x ∈ events, x.index < Arrays.maxLength) (n : Nat) :
    getterCount events n = n := by
  induction events with
  | nil => rfl
  | cons x xs ih =>
    have ordinal := Arrays.indexKey_parses (inside x (.head _))
    have different : Assign.indexKey x.index ≠ lengthKey := by
      intro eq
      rw [eq] at ordinal
      cases ordinal
    rw [getterCount,ite_eq_right different]
    exact ih fun a hit => inside a (.tail _ hit)

def verify (p : Program) :=
  decide (p.task.cells.length ≤ Arrays.maxLength ∧ p.reads = 0) && TypedCallback.verify p.task

structure Completed (p : Program) (mode : Bool) (k : Element) (le : Bool) : Prop where
  common : ∃ updated, Properties.Applied parent lengthKey (p.setup.fields 2) updated
  proto : ∃ updated, Properties.Applied (concrete k) lengthKey (p.setup.fields 1) updated
  own : Installation k p.setup p.configurable
  execute : TypedCallback.Visit p.task mode le .passthrough k
  preserves :
    ∀ c ∈ p.task.calls, ∃ out, TypedCallback.execute p.task mode c = some out ∧
      ∀ n, getterCount out.events n = n

structure Passed (p : Program) (mode : Bool) : Prop where
  direct : ∀ flags : Features, flags.direct = [.passthrough]
  observations : p.reads = 0
  all : ∀ half little, Visits (fun k => Completed p mode k little) (p.task.family.elements half)

theorem sound {p : Program} (ok : verify p = true) (mode : Bool) : Passed p mode := by
  obtain ⟨limits,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨room,reads⟩ := of_decide_eq_true limits
  have pass := TypedCallback.sound checked mode
  refine ⟨Features.only_passthrough,reads,?_⟩
  intro half little
  have list := pass.constructors ⟨false,false,false⟩ rfl half little
  have always : Visits (TypedCallback.Visit p.task mode little .passthrough)
      (p.task.family.elements half) := by cases list with | next first _ => exact first
  apply TypedArrayFamily.visits_iff.mpr
  intro k occurs
  have visit := TypedArrayFamily.visits_iff.mp always k occurs
  obtain ⟨defined,base⟩ := chain k p.setup
  refine ⟨base,⟨_,defined⟩,installation k p.setup p.configurable,visit,?_⟩
  intro c member
  obtain ⟨mem,image,_⟩ := visit
  have again : TypedCallback.verifyMode p.task mode = true := by
    rw [TypedCallback.verify,Bool.and_eq_true,Bool.and_eq_true] at checked
    cases mode
    · exact checked.1.2
    · exact checked.2
  have good := (Values.checked_all _ _).mp again c member
  obtain ⟨trace,_,run,_⟩ := (TypedCallback.confirmed good).checked
  have valid := (TypedArrays.Callback.checked (q:=TypedCallback.machine p.task mode c) room run).1
  refine ⟨trace,run,fun n => untouched ?_ n⟩
  intro event seen
  exact Nat.lt_of_lt_of_le (TypedCallback.physical image valid seen).1 room

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok strict⟩
end JsProof.Test262.TypedCallbackLength
