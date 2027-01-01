import FlowGeneratorControlRequest
import Test262GeneratorControl

/-! Driver instructions. Both operands of a check use the memory produced
by the preceding instruction. A failed request still has a visible trace
up through the throw before the chosen target inspects the result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)
open GeneratorControl (Memory Observation Send Target Accepted)
open Flow.Linear (fetch insist)
open GeneratorControl (Step Ran)
abbrev Log := List GeneratorControl.Event

def assign (name : String) (ini : GeneratorControl.Initial) : Code Memory Log :=
  (.action (fun h => ini.eval h) "initializer" : Code Memory V).bind fun v =>
    .read fun h => fetch (h.set name v) fun t => .write t (.done [])

def assertion (a b : GeneratorControl.Term) : Code Memory Log :=
  .read fun s => fetch (a.eval s) fun x =>
    .read fun t => fetch (b.eval t) fun y =>
      insist (Test262.Properties.same x y) (.done [.same x y])

def accept (target : Target) (o : Observation) : Task Log :=
  .read fun s =>
    match target.apply s o.output with
    | some t => .write t (.done [.request target o])
    | none => .blocked "unexpected generator result"

def compile : GeneratorControl.Command → Task Log
  | .ctor _ | .generator .. | .reserve _ => .done []
  | .set _ name ini => Flow.Linear.Port.includeCode memory (assign name ini)
  | .ask target msg => (invoke msg).bind (accept target)
  | .same a b => Flow.Linear.Port.includeCode memory (assertion a b)

variable {s t : Frame} {es : Log} {c : GeneratorControl.Command}

theorem accepted {target : Target} {o : Observation} :
    Runs sys (accept target o) s es t ↔ es = [.request target o] ∧ Accepted s target o.output t := by
  rw [accept,Runs.read_iff,← GeneratorControl.accepted_iff]
  cases target.apply s o.output with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad⟩; cases bad
  | some u =>
    rw [Runs.write_iff,Runs.done_iff,Option.some.injEq,eq_comm (a := u)]
    exact and_congr eq_comm Iff.rfl

theorem assigned {name : String} {ini : GeneratorControl.Initial} {decl : Bool} :
    Runs sys (Flow.Linear.Port.includeCode memory (assign name ini)) s es t ↔
      GeneratorControl.Step s (.set decl name ini) (es,t) := by
  rw [Flow.Linear.Port.runs,assign,Flow.Linear.sequence,Flow.Linear.action]
  constructor
  · rintro ⟨r,hit,rfl⟩
    obtain ⟨⟨v,h⟩,got,eq⟩ := YieldDelegate.unpack hit
    rw [effect,Flow.Linear.lookup] at eq
    obtain ⟨u,put,eq⟩ := YieldDelegate.unpack eq
    cases eq
    exact .set got put
  · intro h
    cases h with
    | set got put =>
      refine ⟨_,?_,rfl⟩
      refine GeneratorControl.repack got ?_
      rw [effect,Flow.Linear.lookup]
      exact GeneratorControl.repack put rfl

theorem asserted {a b : GeneratorControl.Term} :
    Runs sys (Flow.Linear.Port.includeCode memory (assertion a b)) s es t ↔
      GeneratorControl.Step s (.same a b) (es,t) := by
  rw [Flow.Linear.Port.runs,assertion,effect,Flow.Linear.lookup]
  constructor
  · rintro ⟨_,hit,rfl⟩
    obtain ⟨x,left,hit⟩ := YieldDelegate.unpack hit
    rw [effect,Flow.Linear.lookup] at hit
    obtain ⟨y,right,hit⟩ := YieldDelegate.unpack hit
    rw [Flow.Linear.test] at hit
    obtain ⟨_,same,hit⟩ := YieldDelegate.unpack hit
    cases hit
    exact .same left right ((Test262.Properties.same_iff x y).mp (GeneratorControl.allowed same))
  · intro h
    cases h with
    | same left right eq =>
      refine ⟨_,?_,rfl⟩
      refine GeneratorControl.repack left ?_
      rw [effect,Flow.Linear.lookup]
      refine GeneratorControl.repack right ?_
      rw [Flow.Linear.test]
      exact GeneratorControl.repack
        (GeneratorControl.entrust ((Test262.Properties.same_iff _ _).mpr eq)) rfl

theorem step_iff : Runs sys (compile c) s es t ↔ GeneratorControl.Step s c (es,t) := by
  cases c with
  | ctor | generator | reserve =>
    rw [compile,Runs.done_iff,← GeneratorControl.step_iff,GeneratorControl.step,
      Option.some.injEq,Prod.mk.injEq]

  | set => exact assigned
  | ask =>
    rw [compile,Runs.bind_iff]
    constructor
    · rintro ⟨o,r,call,last⟩
      obtain ⟨rfl,ok⟩ := accepted.mp last
      exact .request (invoked.mp call) ok
    · intro h
      cases h with
      | request call ok => exact ⟨_,_,invoked.mpr call,accepted.mpr ⟨rfl,ok⟩⟩
  | same => exact asserted

end JsProof.Test262.GeneratorControlComposition
