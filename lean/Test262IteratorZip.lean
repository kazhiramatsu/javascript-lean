import Test262IteratorZipLaws
import Test262IteratorZipStrict
import Test262Reflexivity

/-!
Kernel-only Script profile for the Joint Iteration proposal. Both
strictness modes preserve the same request, callback and unwind orders.
Dispatch the source to the harness matching its observed assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Iteration.Helper (Request)
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def execute (p : Program) : Option ProgramState := do
  let h ← setup p.sources initial
  run p.actions {heap := h}

def arrayAssertion : Action → Bool
  | .trace _ | .request _ (.array _) => true
  | _ => false

def verify (compare : Bool) (p : Program) :=
  decide (p.actions.any arrayAssertion = compare) && (execute p).isSome

def Passed (compare : Bool) (p : Program) : Prop :=
  p.actions.any arrayAssertion = compare ∧ ∃ h t, setup p.sources initial = some h ∧
    Trace p.actions {heap := h} t ∧ (data t.heap).invalid = false

theorem verified {compare p} (ok : verify compare p = true) : Passed compare p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1,?_⟩
  cases eq : execute p with
  | none => rw [eq] at ok;cases ok.2
  | some t =>
    obtain ⟨h,a,b⟩ := unpack eq
    have trace := trace_iff.mp b
    exact ⟨h,t,a,trace,trace.valid⟩

def Pass (compare strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed compare p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {compare : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify compare p = true) (mode : Bool) : Pass compare mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IteratorZip
