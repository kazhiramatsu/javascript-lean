import FlowForOfScopeProbe
import Test262ForOfScope

/-!
All three lexical profiles retain the original mode gate and raw source
binding. A rejected probe has no successful trace. The empty loop checks
the independent statement following ASI for every choice of loop body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Atom Body Slot globals temporary num)
variable {h t : Memory} {env : Environment} {imm : Bool} {xs ys : List Atom}
  {f : Closure} {fs : List Closure} {answer : Answer}
open ForOf.Lexical (Table Totals)
open ForOf.Lexical (Action EmptyResult)
open ForOf.Lexical (Experiment Pattern Probe Statement Expr Site Timing)



open ForOf (lexAll)
open ForOf.Lexical (Mode allowed read check emptyLoop)
variable {mode : Mode} {strict : Bool} {src : String} {p : ForOf.Lexical.Program}

def Observed : ForOf.Lexical.Program → Prop
  | .compare a expected => Trace (compare a) () expected ()
  | .scope ex => Trace (inspect ex ex.checks) () () ()
  | .asi trailing =>
    ∀ body, Trace (after body trailing) varMemory
      ⟨0,.normal (trailing.getD .undef),trailing.getD .undef⟩
      (varMemory.outerWrite (trailing.getD .undef))

theorem observed_iff : Observed p ↔ ForOf.Lexical.Observed p := by
  cases p with
  | compare a expected =>
    rw [Observed,compare_iff]
    constructor
    · exact .compare
    · intro h;cases h with | compare ok => exact ok
  | scope ex =>
    rw [Observed,inspect_iff]
    constructor
    · exact .scope
    · intro h;cases h with | scope ok => exact ok
  | asi trailing =>
    rw [Observed]
    constructor
    · intro ok
      have trace := ok (fun _ => .blocked "unreachable body")
      rw [Trace,trace_iff,after_eq] at trace
      apply ForOf.Lexical.Observed.empty
      cases h : emptyLoop trailing with
      | none => rw [h] at trace; cases trace
      | some result =>
        rw [h,Option.map_some,Option.some.injEq] at trace
        exact congrArg some (Prod.mk.inj trace).1
    · intro ok body
      cases ok with
      | empty eq =>
        rw [Trace,trace_iff,after_eq,eq]; rfl

theorem check_iff : check p = true ↔ Observed p :=
  ForOf.Lexical.check_iff.trans observed_iff.symm

def Pass (mode : Mode) (strict : Bool) (source : String) : Prop :=
  allowed mode strict = true ∧ ∃ ts p, LexedWith lexAll strict source ts ∧
    read mode ts = some p ∧ Observed p

theorem pass_iff : Pass mode strict src ↔ ForOf.Lexical.Pass mode strict src :=
  and_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl observed_iff))

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) := by
  refine ⟨?_,ts,p,lexedWith lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩
  cases strict <;> rfl

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read mode ts = some p)
    (ok : check p = true) : Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay (ok : Pass mode strict src) :
    (strict = true → mode = .both) ∧
      ∃ ts p, LexedWith lexAll strict src ts ∧ read mode ts = some p ∧ check p = true :=
  ForOf.Lexical.replay (pass_iff.mp ok)

theorem no_strict_eval (source : String) : ¬Pass .eval true source :=
  fun h => ForOf.Lexical.no_strict_eval source (pass_iff.mp h)

end JsProof.Test262.ForOfScopeComposition
