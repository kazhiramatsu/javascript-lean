import Test262IteratorResizeCallbackTrace

/-!
The harness requires a strict true value for assert(x). A negated
assertion first executes Boolean conversion. Filter's empty result
requires a fresh Array of length zero. The collected values are checked
independently of the callback method's completion and log length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)
def Expected.valid (h : Memory) (v : V) : Expected → Prop
  | .ignore => True
  | .value x => v = .primitive x
  | .truth false => v = .primitive (.flag true)
  | .truth true => ArrayCallback.truth v = false
  | .empty => v = .object initial.nodes.length ∧
      Indexed.read h initial.nodes.length lengthKey = some (ArrayFrom.index 0)

def Expected.test (h : Memory) (v : V) : Expected → Bool
  | .ignore => true
  | .value x => decide (v = .primitive x)
  | .truth false => decide (v = .primitive (.flag true))
  | .truth true => decide (ArrayCallback.truth v = false)
  | .empty => decide (v = .object initial.nodes.length ∧
      Indexed.read h initial.nodes.length lengthKey = some (ArrayFrom.index 0))

theorem expected_iff {x : Expected} {h : Memory} {v : V} :
    x.test h v = true ↔ x.valid h v := by
  cases x with
  | ignore => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | truth b => cases b <;> rw [Expected.test,Expected.valid,decide_eq_true_eq]
  | value | empty => rw [Expected.test,Expected.valid,decide_eq_true_eq]

def Case.checkOutput (c : Case) (z : Trail State) : Bool :=
  match z.result with
  | .normal v => z.heap.extra.resized && (decide (z.heap.extra.logRev.reverse = c.values) &&
      c.result.test z.heap v)
  | _ => false

def Case.evaluate (c : Case) (big : Bool) : Bool :=
  (c.run big).any c.checkOutput

structure Verified (c : Case) (big : Bool) (z : Trail State) : Prop where
  steps : ArrayCallback.Executes (c.ops big) initial c.request z
  bound : z.events.length ≤ 4
  resized : z.heap.extra.resized = true
  values : z.heap.extra.logRev.reverse = c.values
  result : ∃ v, z.result = .normal v ∧ c.result.valid z.heap v

variable {c : Case} {big : Bool} {z t : Trail State}

theorem Verified.execution (ok : Verified c big z) : c.run big = some z :=
  ArrayCallback.run_iff.mpr ⟨ok.steps,ok.bound⟩

theorem Verified.unique (x : Verified c big z) (y : Verified c big t) : z = t :=
  Option.some.inj (x.execution.symm.trans y.execution)

theorem evaluate_iff : c.evaluate big = true ↔ ∃ z, Verified c big z := by
  rw [Case.evaluate]
  constructor
  · intro ok
    cases run : c.run big with
    | none => rw [run] at ok;cases ok
    | some z =>
      rw [run] at ok
      change c.checkOutput z = true at ok
      rw [Case.checkOutput] at ok
      cases result : z.result with
      | typeError | throwValue => rw [result] at ok;cases ok
      | normal v =>
        rw [result] at ok
        obtain ⟨resized,rest⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨values,passed⟩ := Bool.and_eq_true_iff.mp rest
        obtain ⟨trace,bound⟩ := ArrayCallback.run_iff.mp run
        exact ⟨z,trace,bound,resized,of_decide_eq_true values,v,result,expected_iff.mp passed⟩
  · rintro ⟨z,verified⟩
    obtain ⟨v,out,test⟩ := verified.result
    rw [verified.execution]
    change c.checkOutput z = true
    rw [Case.checkOutput,out]
    exact Bool.and_eq_true_iff.mpr ⟨verified.resized,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true verified.values,expected_iff.mpr test⟩⟩
end JsProof.Test262.IteratorResizeCallback
