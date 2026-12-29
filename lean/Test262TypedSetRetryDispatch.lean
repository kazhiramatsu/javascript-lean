import Test262TypedSetRetryRead

/-!
One ordinary source and one fixed view of a distinct resizable block.
The unmodified set operation is the actual raw-byte transfer. An invalid
receiver must fail at target inspection, before the source is inspected.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetRetry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Visits)
open KeyedTable.Read (Reader take word text)
open Assignments (ascii)
open IteratorResize.Read (nat)
open TypedArrayStates (Layout target targetId bufferId)
open TypedSetGate (secondary)
open TypedSetGate.Id (typedSrc)
open TypedSetCopy (slots load)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open DataViews (Bytes zeros)
open Resizable (Block)

def Program.block (p : Program) (e : Element) : Block :=
  ⟨p.count*e.bytes,p.maximum*e.bytes,zeros⟩

def Program.layout (p : Program) (e : Element) : Layout := ⟨e,0,some p.count⟩

def Program.src (p : Program) (e : Element) :=
  TypedSetCopy.fresh p.count e .passthrough

def Program.dst (p : Program) (e : Element) (b : Block) :=
  (p.layout e).record (.live b.size)

def context (a b : Witness) := remote a b (num 0)
def ops (a b : Witness) := rawOps (slots a b) (load a b)
def heap (b : Block) : Heap Bytes := ⟨[],b.data⟩

inductive Reason where
  | typeError | test262Error
  deriving DecidableEq, Repr

inductive Throws (a b : Witness) (n : Nat) (h : Heap Bytes) : Reason → Prop where
  | rejected :
      b.outOfBounds = true →
      Runs (context a b) (ops a b) h .start ⟨.target,.typeError,h⟩ →
      Throws a b n h .typeError
  | sentinel :
      Runs (context a b) (ops a b) h .start ⟨.result,.normal,{h with extra:=rawCopy a b 0 h.extra}⟩ →
      Copied a b 0 n n h.extra (rawCopy a b 0 h.extra) →
      Throws a b n h .test262Error

theorem failed {a b : Witness} (outside : b.outOfBounds = true) (n : Nat) (h : Heap Bytes) :
    Throws a b n h .typeError := by
  have owns : slots a b b.id = some b.view := ite_eq_left rfl
  have size : load a b b.view.buffer = b.capacity := ite_eq_left rfl
  have inspect : TypedArrays.Transfer.inspect (slots a b) (load a b) b.id = none := by
    cases read : TypedArrays.Transfer.inspect (slots a b) (load a b) b.id with
    | none => rfl
    | some val =>
      obtain ⟨v,entry,extent,_⟩ := TypedArrays.Transfer.inspect_iff.mp read
      rw [owns] at entry
      cases entry
      rw [TypedArrays.witness,size] at extent
      have absent := (TypedArrays.out_of_bounds outside).1
      rw [absent] at extent;cases extent
  refine .rejected outside (TypedArrays.Transfer.after_offset (dst:=b.id) (d:=.ofNat 0)
    (start:=some 0) ?_ rfl rfl inspect)
  change TypedArrays.Transfer.typed (TypedArrays.Transfer.branded (slots a b))
    (.object b.id) = some b.id
  rw [TypedArrays.Transfer.typed,TypedArrays.Transfer.branded,owns];rfl

theorem returned {a b : Witness} {n : Nat} (pair : TypedSetCopy.Pair a b n n)
    (same : a.view.element = b.view.element) (h : Heap Bytes) :
    Throws a b n h .test262Error := by
  have room : 0+n ≤ n := Nat.le_of_eq (Nat.zero_add _)
  obtain ⟨normal,copied⟩ := TypedArrays.Transfer.raw_run
    (offset:=num 0) (d:=.ofNat 0) pair.source pair.target same room rfl rfl h
  exact .sentinel normal copied

variable {p : Program} {e : Element}

theorem smaller (short : p.after < p.count) (e : Element) :
    (p.dst e (Resizable.resized bufferId (p.block e) (p.after*e.bytes))).outOfBounds = true := by
  change decide (p.after*e.bytes < 0 ∨ p.after*e.bytes < 0+p.count*e.bytes) = true
  rw [Nat.zero_add]
  exact decide_eq_true (.inr (Nat.mul_lt_mul_of_pos_right short e.positive))

theorem unchanged (small : p.count ≤ 4096) (e : Element) :
    TypedSetCopy.Pair (p.src e) (p.dst e (p.block e)) p.count p.count :=
  TypedSetCopy.apart (k:=e) (e:=e) (g:=.passthrough) (f:=.passthrough) small small
end JsProof.Test262.TypedSetRetry
