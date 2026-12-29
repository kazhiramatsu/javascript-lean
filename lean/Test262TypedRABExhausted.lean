import Test262TypedRABExhaustedStore
import Test262TypedRABExhaustedTrace

/-!
Length-tracking Int8Array.prototype.values. Validate at creation
and on every still-open request. Completion is sticky across following
successful resizes. The current array and the saved iterator are
separate observations even when the view is entirely out of bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABExhausted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open Resizable (Block Resize resized)
open DataViews (zeros)
open IteratorResize (Region owner iterator layout heap request)
open IteratorIndexed (Level)
open TypedRABLength (Shape)
open KeyedTable.Read (take word datum Reader)
open IteratorResize.Read (nat)

open TypedRABIterator (slots create Started)
open StringScripts (proto)
open IteratorIndexed (base)

def start := (iterator .value).active

def execute (p : Program) (le : Bool) :=
  match seed p le 0 p.contents p.block with
  | none => false
  | some b => run p le p.commands b start

def verify (p : Program) :=
  decide (p.start ≤ p.maximum ∧ p.maximum ≤ 4096 ∧ p.offset ≤ p.start) &&
    checks p p.block p.initial && execute p false && execute p true

structure Completed (p : Program) (le : Bool) (b : Block) : Prop where
  stored : Initialized p le 0 p.contents p.block b
  issued : Started p.region .int8 b .value
  steps : Trace p le p.commands b start

structure Passed (p : Program) : Prop where
  capacity : p.start ≤ p.maximum
  exact : p.maximum ≤ 4096
  made : TypedRABLength.Created p.shape .int8 p.start
  measured : Checked p p.block p.initial
  orders : ∀ le : Bool, ∃ b, Completed p le b

variable {p : Program} {le : Bool} {b : Block}

theorem started (stored : Initialized p le 0 p.contents p.block b)
    (inside : p.offset ≤ p.start) : Started p.region .int8 b .value := by
  have valid : TypedArrays.validate (slots p.region .int8) (fun _ => .live b.size)
      (.object owner) = .normal (p.region.record .int8 b) := by
    refine TypedArrays.accepted_iff.mpr ⟨owner,p.region.view .int8,b.size,rfl,?_,rfl,?_,rfl⟩
    · rw [slots,ite_eq_left rfl]
    · rw [TypedArrays.tracking_iff rfl,stored.size.1]
      change p.offset * 1 ≤ p.start
      rw [Nat.mul_one]
      exact inside
  refine ⟨fun d => TypedRABIterator.lookup d _,valid,?_,heap.allocate_fresh (proto base.owner),
    heap.node_allocate _,rfl,rfl,rfl⟩
  rw [create,valid]
  rfl

theorem completed (inside : p.offset ≤ p.start) (ok : execute p le = true) :
    ∃ b, Completed p le b := by
  unfold execute at ok
  cases actual : seed p le 0 p.contents p.block with
  | none => rw [actual] at ok;cases ok
  | some b =>
    rw [actual] at ok
    exact ⟨b,initialized actual,started (initialized actual) inside,trace ok⟩

theorem verified (ok : verify p = true) : Passed p := by
  obtain ⟨a,little⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,big⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨sizes,first⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨fits,limit,live⟩ := of_decide_eq_true sizes
  refine ⟨fits,limit,TypedRABLength.created ?_,checked first,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.mod_one p.offset),
      decide_eq_true live⟩
  · intro le
    cases le
    · exact completed live big
    · exact completed live little

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABExhausted
