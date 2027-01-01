import FlowClassBorrowLoan

/-! Each statement owns a fresh receiver. Isolate its world and
    retain the complete pair of observations, at method lookup and
    after invocation. Universal quantification over the host recovers
    both the arbitrary clock and the arbitrary descriptor hooks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.BoxedMethod.MethodFlow
open Objects BoxedBrand
open Values (Datum Number)
open Flow.Linear (effect sequence fetch insist emit machine isolate)
open Flow (Runs)
open PrimitiveHome (key)

structure Host where
  now : Number
  ops : Hooks
  fmt : Format

def statement (host : Host) : Statement → Code World
  | .direct d => direct host.ops.call d
  | .loan q => loan q host.now host.ops host.fmt

def last (host : Host) : Statement → World
  | .direct d => d.home
  | .loan q => q.transfer.after host.now

def observation (host : Host) (s : Statement) := (last host s,last host s)

theorem one {s : Statement} :
    (∀ host, Runs machine (statement host s) initial (last host s) (last host s)) ↔ s.Proved := by
  cases s with
  | direct d =>
    constructor
    · intro ran
      exact direct_iff.mp (fun call => ran ⟨.posZero,hooks call,format⟩)
    · intro ok host
      exact direct_iff.mpr ok host.ops.call
  | loan q =>
    constructor
    · intro ran now
      exact loan_iff.mp fun ops fmt => ran ⟨now,ops,fmt⟩
    · intro ok host
      exact loan_iff.mpr (ok host.now) host.ops host.fmt

def compile (host : Host) (p : Program) : Flow.Linear.Code Unit (List (World × World)) :=
  Flow.Events.compile (fun s => isolate initial (statement host s)) p

def Executed (p : Program) : Prop :=
  ∀ host, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile host p) ())
    (Flow.VM.start (.done (p.map (observation host))) ())

theorem head {s rest} : Executed (s::rest) ↔ s.Proved ∧ Executed rest := by
  constructor
  · intro ran
    have decompose := fun host => Flow.Events.cons.mp (Flow.VM.execution_iff.mp (ran host))
    constructor
    · apply one.mp
      intro host
      obtain ⟨ev,⟨⟩,_,first,_,eq⟩ := decompose host
      cases eq
      exact (Flow.Linear.isolate_iff.mp first).1
    · intro host
      obtain ⟨_,⟨⟩,_,_,tail,eq⟩ := decompose host
      cases eq
      exact Flow.VM.execution_iff.mpr tail
  · rintro ⟨ok,rest⟩ host
    exact Flow.VM.execution_iff.mpr (Flow.Events.cons.mpr
      ⟨_,(),_,Flow.Linear.isolate_iff.mpr ⟨one.mpr ok host,rfl⟩,
        Flow.VM.execution_iff.mp (rest host),rfl⟩)

theorem executed_iff {p} : Executed p ↔ BigIntMethod.Visits Statement.Proved p := by
  induction p with
  | nil =>
    constructor
    · exact fun _ => .nil
    · exact fun _ _ => Flow.VM.execution_iff.mpr .done
  | cons s rest ih =>
    rw [head,ih]
    constructor
    · exact fun ⟨a,b⟩ => .cons a b
    · intro ok
      cases ok with
      | cons a b => exact ⟨a,b⟩

theorem appended {p q} : Executed (p ++ q) ↔ Executed p ∧ Executed q := by
  induction p with
  | nil =>
    exact ⟨fun h => ⟨executed_iff.mpr .nil,h⟩,fun ⟨_,h⟩ => h⟩
  | cons s rest ih =>
    rw [List.cons_append,head,head,ih]
    exact and_assoc.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.isEmpty = false ∧ Executed p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ BoxedMethod.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,lex,read,nonempty,ran⟩
    exact ⟨a,b,ts,p,lex,read,nonempty,executed_iff.mp ran⟩
  · rintro ⟨a,b,ts,p,lex,read,nonempty,ran⟩
    exact ⟨a,b,ts,p,lex,read,nonempty,executed_iff.mpr ran⟩

end JsProof.Test262.BoxedMethod.MethodFlow
