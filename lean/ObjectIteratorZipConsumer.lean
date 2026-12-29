import ObjectIteratorZipControl
import ObjectArrayFromWrites

/-!
Compose the helper machine with the existing synchronous Array.from
machine. The consumer's auxiliary state retains the zip continuation
across every definition of an array element. A missing semantic result
is sticky, even if a subsequent close or throw masks the operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Consumer

structure Context (S : Type) where
  machine : Machine S
  helper : ObjectId
  iterator : ObjectId
  next : ObjectId
  leave : ObjectId
  symbol : SymbolId
  constructor : ObjectId
  arrayPrototype : ObjectId

structure Frame (S : Type) where
  cell : Helper.Cell S
  lanes : List Lane
  invalid : Bool := false

def expand (h : Helper.Memory S) (xs : List Lane) : Heap (Frame S) :=
  ⟨h.nodes,⟨h.extra,xs,false⟩⟩

def project (h : Heap (Frame S)) : Helper.Memory S := ⟨h.nodes,h.extra.cell⟩

def reject (h : Heap (Frame S)) : Outcome (Frame S) Value :=
  (.typeError,{h with extra := {h.extra with invalid := true}})

def invoke (c : Context S) (h : Heap (Frame S)) (q : Helper.Request) : Outcome (Frame S) Value :=
  match resume c.machine h.extra.lanes (project h) q with
  | none => reject h
  | some r => (r.answer.1,⟨r.answer.2.nodes,⟨r.answer.2.extra,r.lanes,h.extra.invalid⟩⟩)

def hooks (c : Context S) : Hooks (Frame S) where
  callable _ i := i == c.iterator || i == c.next || i == c.leave
  call i receiver args h :=
    if receiver ≠ .object c.helper ∨ args ≠ [] then reject h
    else if i = c.iterator then (.normal receiver,h)
    else if i = c.next then invoke c h .next
    else if i = c.leave then invoke c h .leave
    else reject h

def ops (c : Context S) : ArrayFrom.Ops (Frame S) where
  hooks := hooks c
  length _ _ := none
  construct h ctor n := if ctor = .object c.constructor then
      ArrayFrom.arrayTarget c.arrayPrototype h n else none
  define := ArrayFrom.arrayDefine
  finish := ArrayFrom.arrayLength

def args (c : Context S) : ArrayFrom.Context :=
  {constructor := .object c.constructor,items := .object c.helper,symbol := c.symbol}

def copy (c : Context S) (fuel : Nat) (h : Helper.Memory S) (xs : List Lane) :
    Option (ArrayFrom.End (Frame S)) := do
  let out ← ArrayFrom.run (args c) (ops c) fuel (expand h xs) .start
  guard (!out.heap.extra.invalid)
  return out

variable {c : Context S} {h : Heap (Frame S)} {q : Helper.Request}

theorem invoked (safe : (invoke c h q).2.extra.invalid = false) :
    ∃ r, Resumed c.machine h.extra.lanes (project h) q r ∧
      (invoke c h q).1 = r.answer.1 ∧ project (invoke c h q).2 = r.answer.2 ∧
      (invoke c h q).2.extra.lanes = r.lanes ∧ h.extra.invalid = false := by
  unfold invoke at *
  cases ran : resume c.machine h.extra.lanes (project h) q with
  | none => rw [ran] at safe;cases safe
  | some r =>
    rw [ran] at safe
    exact ⟨r,resume_iff.mp ran,rfl,rfl,rfl,safe⟩

theorem copied {fuel t xs out} (ok : copy c fuel t xs = some out) :
    ArrayFrom.Runs (args c) (ops c) (expand t xs) .start out ∧ out.heap.extra.invalid = false := by
  obtain ⟨result,run,after⟩ := Assign.bind_some_iff.mp ok
  cases safe : result.heap.extra.invalid with
  | true => rw [safe] at after;cases after
  | false =>
    rw [safe] at after
    cases after
    exact ⟨ArrayFrom.sound run,safe⟩

theorem unique {x y t xs a b}
    (aRun : copy c x t xs = some a) (bRun : copy c y t xs = some b) : a = b :=
  (copied aRun).1.unique (copied bRun).1

end Consumer

end JsProof.Objects.Iteration.Zip
