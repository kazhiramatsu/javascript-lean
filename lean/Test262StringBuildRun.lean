import Test262StringBuildLibrary

/-! Every assertion sees the heap from the preceding call, including
writes made before a throwing conversion. The reader also admits
bindings and direct counter checks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringBuild
open Objects
open StringScripts (World Argument)
open Values (Datum Text)

inductive Statement where
  | bind (name : String) (writable : Bool) (x : Argument)
  | capture (localName name : String)
  | typeOf (name : String) (expected : Text)
  | read (name : String) (expected : Datum)
  | invoke (app : Application) (expected : Expected)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (h : World) : Statement → Option World
  | .bind name writable x => StringScripts.define name writable x h
  | .capture _ name => (method name).map fun _ => h
  | .typeOf name s => do
    let _ ← method name
    if s = Assignments.ascii "function" then return h else none
  | .read name d => do
    let .primitive v ← h.extra.read name | none
    if Harness.same v d then return h else none
  | .invoke app want => do
    let out ← app.run h
    if test out want then return out.heap else none

inductive Step (h : World) : Statement → World → Prop where
  | bind : StringScripts.define name writable x h = some t → Step h (.bind name writable x) t
  | capture : method name = some m → Listed m → Step h (.capture alias name) h
  | typeOf : method name = some m → Listed m → Step h (.typeOf name (Assignments.ascii "function")) h
  | read : h.extra.read name = some (.primitive d) → Step h (.read name d) h
  | invoke : Applied app h out → Observed out want → Step h (.invoke app want) out.heap

theorem step_sound (ok : step h st = some t) : Step h st t := by
  cases st with
  | bind => exact .bind ok
  | capture =>
    obtain ⟨m,hit,rfl⟩ := Assign.map_some ok
    exact .capture hit (specified m)
  | typeOf =>
    obtain ⟨m,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => cases yes;cases rest;exact .typeOf hit (specified m)
    next => cases rest
  | read =>
    obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive d =>
      dsimp only at rest
      split at rest
      next yes =>
        cases (Harness.same_iff _ _).mp yes
        cases rest
        exact .read hit
      next => cases rest
    | _ => cases rest
  | invoke =>
    obtain ⟨out,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => cases rest;exact .invoke (applied hit) (observed yes)
    next => cases rest

def run (h : World) : Program → Option World
  | [] => some h
  | st :: rest => (step h st).bind fun t => run t rest

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Step h s t → Runs t ss u → Runs h (s :: ss) u

theorem runs (ok : run h prog = some t) : Runs h prog t := by
  induction prog generalizing h with
  | nil => cases ok;exact .nil
  | cons s ss ih =>
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (step_sound first) (ih rest)

def calls (p : Program) := p.any (fun s => match s with | .invoke .. => true | _ => false)
def check (p : Program) := calls p && (run StringScripts.initial p).isSome
def Verified (p : Program) := calls p = true ∧ ∃ t, Runs StringScripts.initial p t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨called,done⟩ := (Bool.and_eq_true ..).mp ok
  refine ⟨called,?_⟩
  cases hit : run StringScripts.initial p with
  | none => rw [hit] at done;cases done
  | some t => exact ⟨t,runs hit⟩

end JsProof.Test262.StringBuild
