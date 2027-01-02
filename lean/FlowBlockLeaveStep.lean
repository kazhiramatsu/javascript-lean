import FlowBlockBindingsRun
import Test262BlockLeave

/-!
A labelled continue must reach the outer loop. In the nested case
the inner index is still zero and the inner test is true. A normal
exit, a break or a different destination cannot reach the increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockLeaveComposition
open Flow.Linear
open GeneratorMeta (V num)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open BlockBindings (Cmd Exit restore)
open BlockBindingsComposition (load load_eq run run_iff)
open BlockLeave (Frame Middle Counted)
variable {s t u : Frame} {cmd : Cmd} {c : Exit} {x : String} {z : V}
  {p : BlockLeave.Program} {strict : Bool} {m : Middle} {loop : Counted} {n : Nat}

def ordinary (cmd : Cmd) : Code Frame Unit :=
  (run cmd).bind fun
  | .normal => .done ()
  | _ => .blocked "expected normal completion"

theorem ordinary_iff : Trace (ordinary cmd) s () t ↔ BlockBindings.Exec cmd s .normal t := by
  rw [ordinary,bind_iff]
  constructor
  · rintro ⟨exit,u,path,rest⟩
    cases exit <;> try (rw [Trace,trace_iff] at rest;cases rest;done)
    obtain ⟨_,rfl⟩ := done_iff.mp rest
    exact run_iff.mp path
  · exact fun path => ⟨.normal,t,run_iff.mpr path,done_iff.mpr ⟨rfl,rfl⟩⟩

def guardAt (name : String) (limit : Nat) (expected : Bool) : Code Frame Unit :=
  (load name).bind fun
    | .primitive (.number i) => require (i.lt (Values.Number.ofNat limit) = expected) (.done ())
    | _ => .blocked "expected a numeric loop index"

theorem guardAt_iff {wanted} : Trace (guardAt x n wanted) s () t ↔
    BlockLeave.test s x n = some wanted ∧ s = t := by
  rw [Trace,store_trace,guardAt,store_bind,load_eq,BlockLeave.test]
  cases s.load x with
  | none => simp only [Option.map,Bind.bind,Option.bind,reduceCtorEq,false_and]
  | some val =>
    cases val with
    | object | symbol => simp [store,effect]
    | primitive raw =>
      cases raw <;> try (simp [store,effect];done)
      next i =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [store_require]
        by_cases h : i.lt (Values.Number.ofNat n) = wanted
        · rw [h];simp [guard,store,effect]
        · simp [h,guard,store,effect];intro bad;cases bad

def zeroJ : Code Frame Unit := (load "j").bind fun v => require (v = num 0) (.done ())

theorem zeroJ_iff : Trace zeroJ s () t ↔ s.load "j" = some (num 0) ∧ s = t := by
  rw [zeroJ,bind_iff]
  constructor
  · rintro ⟨a,u,read,ok⟩
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at ok
    obtain ⟨rfl,_,rfl⟩ := ok
    rw [Trace,trace_iff,load_eq] at read
    cases h : s.load "j" with
    | none => rw [h] at read; cases read
    | some v => rw [h] at read;cases read; exact ⟨rfl,rfl⟩
  · rintro ⟨found,rfl⟩
    refine ⟨num 0,s,?_,?_⟩
    · rw [Trace,trace_iff,load_eq,found];rfl
    · rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff]
      exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.BlockLeaveComposition
