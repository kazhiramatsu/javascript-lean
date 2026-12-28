import Test262TypedCtorBufferObserve

/-!
Execute a sequence against one buffer observation. Every subsequent
call sees the last state, including abrupt completions. Detach-capable
jobs require exactly one detach per callback. Size failures must occur
at the primitive entry gate, before any user prototype getter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

open TypedArrays.Region (run run_iff)
open TypedArrays.Entry (First Path Enter gate gate_iff proceed)
open TypedArrayFamily (address)

inductive Sequence (host : Bool) (e : Element) (b : Backing) : List Check → State → Prop where
  | done : s.detached = (if host then 1 else 0) → Sequence host e b [] s
  | more :
      Enter (some (address .constructor e)) (.object bufferId) (.ok (.input bufferId)) →
      c.Converted e b →
      Constructed (c.input e b) targetId s (out,t) →
      Satisfied e t q out →
      Sequence host e b rest t →
      Sequence host e b (⟨c,q⟩ :: rest) s

def reaches (host : Bool) (e : Element) (b : Backing) : List Check → State → Bool
  | [],s => decide (s.detached = if host then 1 else 0)
  | x::xs,s =>
    let (out,t) := run (x.call.input e b) targetId s
    x.claim.accepts out && reaches host e b xs t

theorem reaches_iff {host : Bool} {e : Element} {b : Backing} {s : State} {xs : List Check} :
    reaches host e b xs s = true ↔ Sequence host e b xs s := by
  induction xs generalizing s with
  | nil =>
    rw [reaches,decide_eq_true_eq]
    exact ⟨.done,fun x => by cases x with | done ok => exact ok⟩
  | cons x xs ih =>
    obtain ⟨c,q⟩ := x
    rw [reaches]
    dsimp only
    cases observed : run (c.input e b) targetId s with
    | mk out t =>
      have made := run_iff.mp observed
      rw [Bool.and_eq_true,accepts_iff made,ih]
      constructor
      · exact fun ⟨yes,rest⟩ => .more .object (c.converted e b) made yes rest
      · intro seq
        cases seq with
        | more _ _ seen yes rest =>
          cases made.unique seen
          exact ⟨yes,rest⟩

def failed (target : ObjectId) (x : First × Name) :=
  match gate (some target) x.1 with
  | .ok _ => false
  | .error cause => decide (cause = x.2.cause)

structure Skipped (i : ObjectId) (x : First × Name) : Prop where
  entered : Enter (some i) x.1 (.error x.2.cause)
  before : ∀ h : Heap Unit, ∀ next : Path → Heap Unit → Except Error ObjectId × Heap Unit,
    proceed (some i) x.1 h next = (.error x.2.cause,h)

theorem failed_iff {i : ObjectId} {x : First × Name} : failed i x = true ↔ Skipped i x := by
  constructor
  · intro ok
    rw [failed] at ok
    cases seen : gate (some i) x.1 with
    | ok p => rw [seen] at ok;cases ok
    | error cause =>
      rw [seen] at ok
      obtain rfl : cause = x.2.cause := of_decide_eq_true ok
      exact ⟨gate_iff.mp seen,TypedArrays.Entry.early (gate_iff.mp seen)⟩
  · intro ok
    rw [failed,gate_iff.mpr ok.entered]
    exact decide_eq_true rfl

def Early (n : Name) :=
  let t := TypedCtorProto.Target.accessor
  t.Setup ∧ Skipped TypedCtorProto.targetId (.symbol 0,n) ∧
    Get TypedCtorProto.calls t.world TypedCtorProto.targetId ConstructorRealm.protoKey
      (.object TypedCtorProto.targetId) 1 TypedCtorProto.raised

def permitted (host : Bool) (e : Element) (b : Backing) :=
  b.bytes e ≤ 131072 ∧ (b.shared = true → host = false ∧ b.resizable = false)

def Body.verify (host : Bool) (e : Element) : Body → Bool
  | .window b gone steps =>
      decide (b.bytes e ≤ 131072 ∧ (b.shared = true → host = false ∧ b.resizable = false)) &&
      reaches host e b steps (start e b gone)
  | .sizes args => !host && args.all (failed (address .constructor e))
  | .prototype n => !host && failed TypedCtorProto.targetId (.symbol 0,n)

def Performed (host : Bool) (e : Element) : Body → Prop
  | .window b gone steps => permitted host e b ∧ Sequence host e b steps (start e b gone)
  | .sizes args => host = false ∧ ∀ x ∈ args, Skipped (address .constructor e) x
  | .prototype n => host = false ∧ Early n

theorem performed_iff {host : Bool} {e : Element} {p : Body} :
    p.verify host e = true ↔ Performed host e p := by
  cases p with
  | window b gone xs =>
    rw [Body.verify,Performed,Bool.and_eq_true,decide_eq_true_eq,reaches_iff,permitted]
  | sizes args =>
    rw [Body.verify,Performed,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all]
    exact ⟨fun ⟨off,ok⟩ => ⟨off,fun x mem => failed_iff.mp (ok x mem)⟩,
      fun ⟨off,ok⟩ => ⟨off,fun x mem => failed_iff.mpr (ok x mem)⟩⟩
  | prototype n =>
    rw [Body.verify,Performed,Bool.and_eq_true,Bool.not_eq_true',failed_iff]
    exact ⟨fun ⟨off,early⟩ => ⟨off,TypedCtorProto.Target.setup _,early,TypedCtorProto.failure.1⟩,
      fun ⟨off,early⟩ => ⟨off,early.2.1⟩⟩
end JsProof.Test262.TypedCtorBuffer
