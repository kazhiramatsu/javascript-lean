import Test262FunctionNameEditsRules

/-! All descriptor observations precede the declaration edit and the helper calls. No query or invocation is dropped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

def execute (p : Program) : Option Store := do
  let m ← snapshot p.queries initial
  let h ← install m f p.direct (value p.expected)
  calls p p.invocations h

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  Tables ∧ ∃ m h t, Snapshots p.queries initial m ∧ Installed m f p.direct (value p.expected) h ∧
    Calls p p.invocations h t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : execute p with
  | none => rw [r] at ok;cases ok
  | some t =>
    obtain ⟨m,probes,r⟩ := Assign.bind_some_iff.mp r
    obtain ⟨h,edit,r⟩ := Assign.bind_some_iff.mp r
    exact ⟨tables,m,h,t,snapshots probes,installed edit,called r⟩

end JsProof.Test262.FunctionNameEdits
