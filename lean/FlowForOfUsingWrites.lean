import FlowForOfUsingIteration
import FlowLinearSnapshot
import Test262ForOfUsingProgram

/-!
Interleave the writes to f[i++] with disposal. Each write uses the
old index and advances exactly once, before invoking the disposer.
The end table is a projection of those writes. A later invocation
reads the saved closure from the table and its slot from the final
lexical memory. Missing closures or failed invocations remain absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfUsingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Table)
open ForOf.Using (Hint Record AwaitState Visit value record method success)
variable {k : Hint} {env : Environment} {s t : Memory} {x n : Nat}
  {f : Closure} {stack rest : List Record} {jobs : List (Async.Job Nat)}

variable {a b : Table} {xs ys : List Nat} {fs : List Closure} {seen : List Visit}

def publish (i : Nat) (fn : Closure) : Code Table Nat :=
  .read fun table => .write ((i,fn)::table) (.done (i+1))

theorem publish_iff {next : Nat} : Trace (publish n f) a next b ↔
    next = n+1 ∧ b = ForOf.Lexical.assign a n f := by
  rw [Trace,trace_iff]
  change some (n+1,ForOf.Lexical.assign a n f) = some (next,b) ↔ _
  rw [Option.some.injEq,Prod.mk.injEq,eq_comm (a := n+1),eq_comm (a := ForOf.Lexical.assign a n f)]

inductive Indexed (kind : Hint) (old : Environment) :
    Memory → Nat → Table → List Nat → Memory → Table → List Closure → List Visit → Prop
  | done {h i table} : Indexed kind old h i table [] h table [] []
  | next {h i table resource stack u fn addr j updated work tail z final closures visits} :
      Installed kind old h resource stack u fn →
      Trace (savedAddress fn) () addr () →
      Trace (publish i fn) table j updated →
      Disposed kind resource h.locals.length stack work [] →
      Indexed kind old u j updated tail z final closures visits →
      Indexed kind old h i table (resource::tail) z final (fn::closures)
        (⟨h.locals.length,resource,addr,work⟩::visits)

theorem indexed_iff : Indexed k env s n a xs t b fs seen ↔
    Iterations k env s xs t fs seen ∧ b = ForOf.Using.store n a fs := by
  constructor
  · intro run
    induction run with
    | done => exact ⟨.done,rfl⟩
    | next add addr write dispose _ ih =>
      obtain ⟨rfl,rfl⟩ := publish_iff.mp write
      exact ⟨.next add addr dispose ih.1,ih.2⟩
  · rintro ⟨run,rfl⟩
    induction run generalizing n a with
    | done => exact .done
    | next add addr dispose _ ih =>
      exact .next add addr (publish_iff.mpr ⟨rfl,rfl⟩) dispose ih

def readAt (h : Memory) (table : Table) (i : Nat) : Query.Op (Option Answer) :=
  (snapshot h (fetch (ForOf.Lexical.atIndex table i) LexicalMemory.invoke)).bind
    fun result => .done (result.map Prod.fst)

theorem readAt_eq (h table i) :
    Query.eval (readAt h table i) = some (ForOf.Lexical.callAt h table i) := by
  rw [readAt,Query.bind,Query.eval,snapshot_eq,Flow.Linear.lookup,ForOf.Lexical.callAt]
  cases ForOf.Lexical.atIndex table i with
  | none => rfl
  | some fn =>
    dsimp only [Bind.bind,Option.bind]
    rw [LexicalMemory.invoke_eq]
    cases fn.invoke h <;> rfl

def invoke (h : Memory) (table : Table) : Nat → Nat → Query.Op (List (Option Answer))
  | _,0 => .done []
  | i,count+1 => (readAt h table i).bind fun y =>
      (invoke h table (i+1) count).bind fun rest => .done (y::rest)

theorem invoke_eq (h table i count) :
    Query.eval (invoke h table i count) = some (ForOf.Using.collectAt h table i count) := by
  induction count generalizing i with
  | zero => rfl
  | succ count ih =>
    rw [invoke,Query.bind,readAt_eq,ForOf.Using.collectAt]
    dsimp only [Bind.bind,Option.bind]
    rw [Query.bind,ih]
    rfl

def Captured (kind : Hint) (items wants : List Nat) : Prop :=
  items.length = 3 ∧ ∃ h table functions visits,
    Indexed kind [] ForOf.Using.initial 0 [] items h table functions visits ∧
    Trace (invoke h table 0 3) () (ForOf.Lexical.answers (wants.map value)) ()

theorem captured_iff : Captured k xs ys ↔ ForOf.Using.Observed k xs ys := by
  constructor
  · rintro ⟨size,h,table,functions,visits,run,result⟩
    obtain ⟨steps,rfl⟩ := indexed_iff.mp run
    rw [Trace,Query.trace,invoke_eq,Option.some.injEq] at result
    exact ⟨size,_,_,_,iterations_iff.mp steps,result.symm⟩
  · rintro ⟨size,h,functions,visits,run,result⟩
    refine ⟨size,_,_,_,_,indexed_iff.mpr ⟨iterations_iff.mpr run,rfl⟩,?_⟩
    rw [Trace,Query.trace,invoke_eq,result]

end JsProof.Test262.ForOfUsingComposition
