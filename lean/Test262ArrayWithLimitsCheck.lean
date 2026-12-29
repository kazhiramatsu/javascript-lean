import Test262ArrayWithLimitsPrepare
import Test262ArrayCopyInvoke

/-!
Each statement has a fresh, non-escaping literal and no declaration or
callback visible to a later statement. Normal results must be fresh arrays.
A power occurrence needs only an out-of-range final integer for that
specific expression, not an exact implementation of exponentiation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayWithLimits
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take number Reader)
open ArrayPrepare.Read (raises)
open IteratorCells (Memory literal plain Elements)
open IteratorCells.Id (source arrayProto)
open TypedPowerLimit (Index target answer)
open ArraySearch (truncate toLength)
open Objects.Compound.Power (Engine ExactAt)

def Call.call (c : Call) (n : Number) : ArrayCopy.Call :=
  ⟨.replaced,[.number n,.number c.value]⟩

def Call.accept (c : Call) (n : Number) : Bool :=
  if c.throws then (ArrayRange.index c.xs.length (truncate n)).isNone
  else !c.idx.uses && (ArrayCopy.normal ops c.heap (c.call n) (.object source)).isSome

def Call.check (c : Call) := c.initial && (c.idx.eval target).any c.accept

def Call.Condition (c : Call) (engine : Engine) : Prop :=
  c.idx.uses = true → ∃ n, c.idx.eval (answer engine) = some n ∧ c.outside n

def Call.Result (c : Call) (n : Number) : Prop :=
  if c.throws then
    ArrayRange.Executes ops c.heap (c.request n) c.error 0 ∧
    ∃ i, c.heap.node i = none ∧ c.error.1 = .throwValue (.object i) ∧
      c.error.2.node i = some {prototype:=some ArrayPrepare.rangeProto} ∧
      ∀ j o, c.heap.node j = some o → c.error.2.node j = some o
  else ∃ i t k, ArrayRange.Executes ops c.heap (c.request n) (.normal (.object i),t) k ∧
    c.heap.node i = none ∧ ∃ o, t.node i = some o ∧ o.prototype = some arrayProto

structure Completed (c : Call) : Prop where
  found : Located c
  exactTarget : ∀ engine, ExactAt engine 2 53 → c.Condition engine
  run : ∀ engine, c.Condition engine →
    ∃ n, c.idx.eval (answer engine) = some n ∧ c.Result n

variable {c : Call} {n : Number}

theorem finished (h : Located c) (ok : c.accept n = true) : c.Result n := by
  unfold Call.accept at ok
  unfold Call.Result
  split at ok
  · next yes =>
    rw [ite_eq_left yes]
    apply h.failed
    unfold Call.outside
    cases pos : ArrayRange.index c.xs.length (truncate n) with
    | none => rfl
    | some => rw [pos] at ok;cases ok
  · next no =>
    rw [ite_eq_right no]
    have good := (Bool.and_eq_true_iff.mp ok).2
    cases run : ArrayCopy.normal ops c.heap (c.call n) (.object source) with
    | none => rw [run] at good;cases good
    | some final =>
      obtain ⟨i,t⟩ := final
      have made := ArrayCopy.normal_iff.mp run
      obtain ⟨k,ran,_⟩ : ∃ k, ArrayRange.Executes ops c.heap (c.request n)
          (.normal (.object i),t) k ∧ k ≤ 16 := made.1
      exact ⟨i,t,k,ran,ArrayCopy.identity made⟩

theorem powered (uses : c.idx.uses = true) (ok : c.accept n = true) :
    c.throws = true ∧ c.outside n := by
  unfold Call.accept at ok
  split at ok
  · next yes =>
    refine ⟨yes,?_⟩
    unfold Call.outside
    cases pos : ArrayRange.index c.xs.length (truncate n) with
    | none => rfl
    | some => rw [pos] at ok;cases ok
  · have no := (Bool.and_eq_true_iff.mp ok).1
    rw [uses] at no;cases no

theorem completed (ok : c.check = true) : Completed c := by
  obtain ⟨setup,yes⟩ := Bool.and_eq_true_iff.mp ok
  have found := located setup
  cases calcIndex : c.idx.eval target with
  | none => rw [calcIndex] at yes;cases yes
  | some n =>
    rw [calcIndex] at yes
    change c.accept n = true at yes
    refine ⟨found,fun engine exactAt uses => ⟨n,
      (TypedPowerLimit.translated exactAt c.idx).trans calcIndex,(powered uses yes).2⟩,?_⟩
    intro engine satisfied
    cases uses : c.idx.uses with
    | false =>
      have eq : c.idx.eval (answer engine) = c.idx.eval target := by
        cases step : c.idx with
        | literal => rfl
        | power => rw [step] at uses;cases uses
      exact ⟨n,eq.trans calcIndex,finished found yes⟩
    | true =>
      obtain ⟨actual,hit,miss⟩ := satisfied uses
      refine ⟨actual,hit,?_⟩
      rw [Call.Result,ite_eq_left (powered uses yes).1]
      exact found.failed miss

end JsProof.Test262.ArrayWithLimits
