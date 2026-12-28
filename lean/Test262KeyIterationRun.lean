import Test262KeyIterationObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open Objects

structure Program where
  setup : List Setup
  receiver : String
  api : API
  goal : Goal
  deriving Repr, Lean.ToExpr

def allowed (h : World) (i : ObjectId) : API → Bool
  | .keys => true
  | .names => !h.extra.functions.contains i

def execute (p : Program) : Option Bool := do
  let h ← prepare initial p.setup
  let i ← resolve h p.receiver
  guard (allowed h i p.api)
  let (temp,t) ← prior h i p.goal.copies
  let out ← snapshot t i p.api
  let .normal j := out.result | none
  return observe out.heap j temp p.goal

def check (p : Program) := (execute p).getD false

def Verified (p : Program) : Prop :=
  ∃ h i temp t out j, Prepared initial p.setup h ∧ resolve h p.receiver = some i ∧
    allowed h i p.api = true ∧ Prefix h i p.goal.copies temp t ∧
    Enumerate.Enumerates ops t p.api.method (.object i) out ∧ out.result = .normal j ∧
    Enumerate.ResultArray ops out j ∧ Observations out.heap j temp p.goal

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have completed : execute p = some true := by
    unfold check at ok
    cases ran : execute p with
    | none => rw [ran] at ok;cases ok
    | some b => rw [ran] at ok;cases b <;> cases ok;rfl
  obtain ⟨h,setup,rest⟩ := Assign.bind_some_iff.mp completed
  obtain ⟨i,site,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨valid,more⟩ := DescriptorScripts.guard_then.mp tail
  obtain ⟨⟨temp,t⟩,copy,after⟩ := Assign.bind_some_iff.mp more
  obtain ⟨out,run,last⟩ := Assign.bind_some_iff.mp after
  have steps := (snapshot_iff.mp run).2
  cases done : out.result with
  | normal j =>
    rw [done] at last
    exact ⟨h,i,temp,t,out,j,prepare_iff.mp setup,site,valid,prior_sound copy,
      steps,done,steps.array done,observed (Option.some.inj last)⟩
  | _ => rw [done] at last;cases last

end JsProof.Test262.KeyIteration
