import Test262AtomicNotify
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicNotify.Tests


def test (s : String) (helper := false) :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkAs helper p

def lead (ctor := "SharedArrayBuffer") :=
  "const i32a = new Int32Array(new " ++ ctor ++ "(Int32Array.BYTES_PER_ELEMENT*4));"

def stmt (s : String) (answer := "0") :=
  let expr := "Atomics.notify(i32a, 0" ++ s ++ ")"
  "assert.sameValue(" ++ expr ++ "," ++ answer ++ ",\"" ++ expr ++ " returns " ++ answer ++ "\");"

def loop (body : String) (gap := "") := lead "SharedArrayBuffer" ++
  "NaNs.forEach(nan" ++ gap ++ "=>{" ++ body ++ "});"

example : test (lead "SharedArrayBuffer" ++ stmt "") = true := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", -3" ++ stmt ", undefined") = true := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", Number.POSITIVE_INFINITY") = true := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", {valueOf: 8}") = true := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", '33'") = true := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", nan") = false := by kernel_rfl
example : test (lead "ArrayBuffer" ++ stmt "") = false := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", '33'" "1") = false := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt ", {valueOf: 9}") = false := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt "" ++ "extra();") = false := by kernel_rfl
example : test (lead "SharedArrayBuffer" ++ stmt "") true = false := by kernel_rfl
example : test (loop (stmt ", nan")) true = true := by kernel_rfl
example : test (loop (stmt ", nan")) = false := by kernel_rfl
example : test (loop (stmt ", nan") "\n") true = false := by kernel_rfl
example : test (loop (stmt ", nan" "1")) true = false := by kernel_rfl
example : test (loop (stmt ", undefined")) true = false := by kernel_rfl
example : test (loop (stmt ", nan") ++ "extra();") true = false := by kernel_rfl

def state : State Nat :=
  ⟨45,fun key => if key = 4 then [.blocking 6,.pending 1 2 [88],.pending 8 3 [89]] else
      [.blocking 0],[.wake 5]⟩

example : (notify 1 4 (.finite 2) state).1 = 2 := by kernel_rfl
example : (notify 1 4 (.finite 2) state).2.events = [.wake 5,.wake 6,.resolve 2 [88]] := by kernel_rfl
example : (notify 1 4 (.finite 2) state).2.waiting 4 = [.pending 8 3 [89]] := by kernel_rfl
example : (notify 1 4 .unlimited state).2.waiting 3 = [.blocking 0] := by kernel_rfl
example : (notify 1 4 (.finite 9) state).2.events =
    [.wake 5,.wake 6,.resolve 2 [88],.send 8 3 [89]] := by kernel_rfl
example : (notify 1 4 (normalize .nan) state).2.events = [.wake 5] := by kernel_rfl
example : (notify 1 4 (normalize (.ofInt (-3))) state).1 = 0 := by kernel_rfl
example : (notify 1 4 .unlimited (notify 1 4 (.finite 2) state).2).1 = 1 := by kernel_rfl


end JsProof.Test262.AtomicNotify.Tests

#print axioms JsProof.Test262.AtomicNotify.Count
#print axioms JsProof.Test262.AtomicNotify.normalize
#print axioms JsProof.Test262.AtomicNotify.normalized
#print axioms JsProof.Test262.AtomicNotify.positive
#print axioms JsProof.Test262.AtomicNotify.negative
#print axioms JsProof.Test262.AtomicNotify.Waiter
#print axioms JsProof.Test262.AtomicNotify.Effect
#print axioms JsProof.Test262.AtomicNotify.dispatch
#print axioms JsProof.Test262.AtomicNotify.Count.used
#print axioms JsProof.Test262.AtomicNotify.Count.le
#print axioms JsProof.Test262.AtomicNotify.Selection
#print axioms JsProof.Test262.AtomicNotify.select
#print axioms JsProof.Test262.AtomicNotify.Selected
#print axioms JsProof.Test262.AtomicNotify.selected
#print axioms JsProof.Test262.AtomicNotify.select_iff
#print axioms JsProof.Test262.AtomicNotify.Selected.unique
#print axioms JsProof.Test262.AtomicNotify.unlimited
#print axioms JsProof.Test262.AtomicNotify.zero
#print axioms JsProof.Test262.AtomicNotify.empty
#print axioms JsProof.Test262.AtomicNotify.State
#print axioms JsProof.Test262.AtomicNotify.notify
#print axioms JsProof.Test262.AtomicNotify.notified
#print axioms JsProof.Test262.AtomicNotify.vacant
#print axioms JsProof.Test262.AtomicNotify.Event
#print axioms JsProof.Test262.AtomicNotify.Store
#print axioms JsProof.Test262.AtomicNotify.symbol
#print axioms JsProof.Test262.AtomicNotify.realm
#print axioms JsProof.Test262.AtomicNotify.native
#print axioms JsProof.Test262.AtomicNotify.inspect
#print axioms JsProof.Test262.AtomicNotify.ops
#print axioms JsProof.Test262.AtomicNotify.source
#print axioms JsProof.Test262.AtomicNotify.history
#print axioms JsProof.Test262.AtomicNotify.label
#print axioms JsProof.Test262.AtomicNotify.primitive
#print axioms JsProof.Test262.AtomicNotify.called
#print axioms JsProof.Test262.AtomicNotify.Argument
#print axioms JsProof.Test262.AtomicNotify.convert
#print axioms JsProof.Test262.AtomicNotify.digits
#print axioms JsProof.Test262.AtomicNotify.fallback
#print axioms JsProof.Test262.AtomicNotify.convert_total
#print axioms JsProof.Test262.AtomicNotify.input
#print axioms JsProof.Test262.AtomicNotify.index
#print axioms JsProof.Test262.AtomicNotify.validated
#print axioms JsProof.Test262.AtomicNotify.Probe
#print axioms JsProof.Test262.AtomicNotify.Probe.check
#print axioms JsProof.Test262.AtomicNotify.Probe.Checked
#print axioms JsProof.Test262.AtomicNotify.checked_iff
#print axioms JsProof.Test262.AtomicNotify.Probe.Checked.action
#print axioms JsProof.Test262.AtomicNotify.Program
#print axioms JsProof.Test262.AtomicNotify.Program.nan
#print axioms JsProof.Test262.AtomicNotify.Program.entries
#print axioms JsProof.Test262.AtomicNotify.run
#print axioms JsProof.Test262.AtomicNotify.Runs
#print axioms JsProof.Test262.AtomicNotify.run_iff
#print axioms JsProof.Test262.AtomicNotify.Trace
#print axioms JsProof.Test262.AtomicNotify.series
#print axioms JsProof.Test262.AtomicNotify.lex
#print axioms JsProof.Test262.AtomicNotify.Argument.label
#print axioms JsProof.Test262.AtomicNotify.argument
#print axioms JsProof.Test262.AtomicNotify.readProbe
#print axioms JsProof.Test262.AtomicNotify.readBoundary
#print axioms JsProof.Test262.AtomicNotify.readProgram
#print axioms JsProof.Test262.AtomicNotify.parse
#print axioms JsProof.Test262.AtomicNotify.consumed
#print axioms JsProof.Test262.AtomicNotify.succeeds
#print axioms JsProof.Test262.AtomicNotify.check
#print axioms JsProof.Test262.AtomicNotify.Effects
#print axioms JsProof.Test262.AtomicNotify.succeeds_iff
#print axioms JsProof.Test262.AtomicNotify.check_iff
#print axioms JsProof.Test262.AtomicNotify.Pass
#print axioms JsProof.Test262.AtomicNotify.pass_both
#print axioms JsProof.Test262.AtomicNotify.pass_sloppy
#print axioms JsProof.Test262.AtomicNotify.pass_strict
#print axioms JsProof.Test262.AtomicNotify.replay
#print axioms JsProof.Test262.AtomicNotify.checkAs
#print axioms JsProof.Test262.AtomicNotify.PassAs
#print axioms JsProof.Test262.AtomicNotify.pass_as
#print axioms JsProof.Test262.AtomicNotify.PassAs.observes
