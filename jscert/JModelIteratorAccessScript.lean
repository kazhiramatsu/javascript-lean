import JModelReadProgram
import JModelAsyncMachine
import Test262IteratorAccess

/-!
Observe getters both before and after the operation. The call hands its
actual context and result to the binding and observation phases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAccessScript
open Test262 IteratorAccess Flow.Linear
open IteratorTrace (Memory localValue)
open AsyncMachine (Ends modify modify_iff checked action_iff)
variable {s t z : Memory} {tests : List Check} {p : IteratorAccess.Program}
  {helper strict : Bool} {src : String}

def inspect : List Check → Code Memory Unit
  | [] => .done ()
  | a::xs => .read fun h =>
    insist (decide (localValue h a.name = some (.primitive a.value))) (inspect xs)

theorem inspect_iff : Ends (inspect tests) s () t ↔ checks s tests = true ∧ s = t := by
  induction tests with
  | nil =>
    rw [inspect,AsyncMachine.relation,Flow.Runs.done_iff,checks]
    exact ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩
  | cons a rest ih =>
    rw [inspect,AsyncMachine.relation,Flow.Runs.read_iff,← AsyncMachine.relation,checked,
      ih,checks,Bool.and_eq_true,and_assoc]

def call (r : Receiver) (op : Operation) : Code Memory (Context × GeneratorMeta.V) :=
  .action (fun h => (invoke r h op).map fun ⟨ctx,v,t⟩ => ((ctx,v),t))
    "unsupported iterator invocation"

theorem call_iff {r op ctx v} :
    Ends (call r op) s (ctx,v) t ↔ invoke r s op = some (ctx,v,t) := by
  rw [call,action_iff]
  cases invoke r s op with
  | none => constructor <;> intro bad <;> cases bad
  | some out =>
    obtain ⟨c,w,z⟩ := out
    constructor <;> intro ok <;> cases ok <;> rfl

def program (p : IteratorAccess.Program) : Code Memory Unit :=
  (Flow.Plan.action (fun _ => initial p.getter p.counters) "unsupported getter setup").bind fun r =>
  (inspect p.before).bind fun _ =>
  (call r p.operation).bind fun out =>
  (modify (fun h => bindResult h out.2 p.target.variableName)).bind fun _ =>
  (modify (fun h => observe out.1 h out.2 p.target.useResult)).bind fun _ =>
  inspect p.after

theorem trace_iff : Ends (program p) s () z ↔ Completed p z := by
  rw [program,AsyncMachine.bind]
  constructor
  · rintro ⟨r,h,init,rest⟩
    obtain ⟨_,_,read,rest⟩ := AsyncMachine.bind.mp rest
    obtain ⟨before,rfl⟩ := inspect_iff.mp read
    obtain ⟨⟨ctx,v⟩,t,call,rest⟩ := AsyncMachine.bind.mp rest
    obtain ⟨_,u,bound,rest⟩ := AsyncMachine.bind.mp rest
    obtain ⟨_,_,seen,last⟩ := AsyncMachine.bind.mp rest
    obtain ⟨after,rfl⟩ := inspect_iff.mp last
    have hit := call_iff.mp call
    exact ⟨r,h,ctx,v,t,u,action_iff.mp init,before,hit,invoked hit,modify_iff.mp bound,
      modify_iff.mp seen,after⟩
  · rintro ⟨r,h,ctx,v,t,u,init,before,hit,_,bound,seen,after⟩
    exact ⟨r,h,action_iff.mpr init,AsyncMachine.bind.mpr ⟨(),h,inspect_iff.mpr ⟨before,rfl⟩,
      AsyncMachine.bind.mpr ⟨(ctx,v),t,call_iff.mpr hit,AsyncMachine.bind.mpr
        ⟨(),u,modify_iff.mpr bound,AsyncMachine.bind.mpr ⟨(),z,modify_iff.mpr seen,
          inspect_iff.mpr ⟨after,rfl⟩⟩⟩⟩⟩⟩

def Script (helper : Bool) :=
  ReadProgram.File lexAll parse program IteratorTrace.initial (fun p _ z =>
    p.helper = helper ∧ ∀ check ∈ p.after, localValue z check.name = some (.primitive check.value))

theorem file : IteratorAccess.Pass helper strict src ↔ Script helper strict src := by
  rw [Script,ReadProgram.file_iff]
  constructor
  · rintro ⟨tokens,q,read,parsed,flag,u,done⟩
    exact ⟨tokens,q,read,parsed,(),u,trace_iff.mpr done,flag,fun _ h => done.all_checks h⟩
  · rintro ⟨tokens,q,read,parsed,⟨⟩,u,path,flag,_⟩
    exact ⟨tokens,q,read,parsed,flag,u,trace_iff.mp path⟩

end JsProof.JSCert.Registered.IteratorAccessScript
