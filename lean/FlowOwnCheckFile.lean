import FlowOwnCheckAssert
import FlowOwnCheckDeclare
import FlowOwnCheckFields

/-!
One Flow plan per statement. Declarations, descriptor installation,
symbol writes, normal assertions and both exception assertions share
the same state and callback trace. Concatenation uses the exact heap
at the boundary. No reset to the source wrapper's initial realm occurs
between statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

def command : Command → Op Unit
  | .declare name kind => introduce name kind
  | .define name k attrs => descriptor name k attrs
  | .writeSymbol name sym init => symbolWrite name sym init
  | .truth term => assertion term (flag true) .truth
  | .same term v => assertion term v (.same v)
  | .throws b q => throws b q

theorem command_iff : Runs sys (command c) s () t ↔ Step s c t := by
  cases c with
  | declare => exact introduce_iff
  | define => exact descriptor_iff
  | writeSymbol => exact symbol_iff
  | truth | same => exact assertion_iff
  | throws => exact throws_iff

def program := Flow.Series.compile command

def Executes (s : State) (cs : List Command) (t : State) := Trace (program cs) s () t

theorem program_iff : Runs sys (program cs) s () t ↔ Ran s cs t := by
  unfold program
  induction cs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .done
    · intro ran; cases ran; rfl
  | cons c cs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      exact .next (command_iff.mp head) (ih.mp tail)
    · intro ran
      cases ran with
      | next head tail => exact ⟨_,command_iff.mpr head,ih.mpr tail⟩

theorem execution_iff : Executes s cs t ↔ Ran s cs t :=
  trace_iff.trans program_iff

theorem run_iff : Executes s cs t ↔ execute s cs = some t :=
  execution_iff.trans execute_iff.symm

theorem append_iff : Executes s (cs ++ ds) t ↔ ∃ mid, Executes s cs mid ∧ Executes mid ds t :=
  Flow.Series.trace_append

theorem unique (a : Executes s cs t) (b : Executes s cs u) : t = u :=
  (IntrinsicPlans.unique a b).2

theorem suffix (first : Executes s cs t) : Executes s (cs ++ ds) u ↔ Executes t ds u := by
  rw [append_iff]
  constructor
  · rintro ⟨_,start,last⟩
    cases unique first start
    exact last
  · exact fun last => ⟨_,first,last⟩

theorem unsupported (bad : step t c = none) (first : Executes s cs t) :
    ¬ Executes s (cs ++ c::ds) u := by
  intro run
  have tail := execution_iff.mp ((suffix first).mp run)
  cases tail with
  | next head _ => rw [step_iff.mpr head] at bad; cases bad

def Success (p : OwnCheck.Program) :=
  p.commands.any Command.observes = true ∧ ∃ t, Executes initial p.commands t

theorem success_iff : Success p ↔ p.Success :=
  and_congr_right' (exists_congr fun _ => execution_iff)

theorem check_iff : p.check = true ↔ Success p :=
  OwnCheck.check_iff.trans success_iff.symm

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ OwnCheck.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' success_iff)

theorem pass {src header body : String} {ts : Tokens} {p : OwnCheck.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩

end JsProof.Test262.OwnCheckComposition
