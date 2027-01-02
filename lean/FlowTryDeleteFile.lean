import FlowTryDeleteBinding
import Test262TryDelete

/-!
Sentinel failure is reachable only after normal fallthrough. Once a
catch finishes, its binding is gone even though deletion was refused.
The final handler must receive the actual ReferenceError, because it
would also catch a sentinel throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryDeleteComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryCatchComposition (Statement Handler read read_eq catchAs catchAs_eq accept accept_iff)
open TryFlowComposition (Implements)
open Values (Text)
variable {s t : World} {name : String} {out : TryFlow.Result V}
open TryDelete (initial str)
variable {p : TryDelete.Program}

open TryDelete (lex parse check)

def failNow : Statement := .done (.thrown (.object 4))

def reject (x : Statement) : Statement := x.bind fun
  | .normal _ => failNow
  | result => .done result

theorem reject_eq {x : Statement} {a : TryCatch.Action} (h : Implements x a) :
    Implements (reject x) (TryDelete.rejectFallthrough a) := by
  intro s
  rw [reject,sequence,h s,TryDelete.rejectFallthrough]
  apply continue_eq; rintro ⟨out,u⟩; cases out <;> rfl

def inspect (want : Text) : Statement :=
  (erase "e").bind fun
    | .normal true => failNow
    | .normal false => (read false "e").bind fun
      | .normal (some (.primitive v)) =>
        if Harness.strict v (.text want) then .done (.normal none) else failNow
      | _ => .blocked "missing catch value"
    | _ => .blocked "delete failed abruptly"

theorem inspect_eq (want : Text) : Implements (inspect want) (TryDelete.inspect want) := by
  intro s
  rw [inspect,sequence,erase_eq,TryDelete.inspect]
  apply continue_eq; rintro ⟨result,t⟩
  cases result with
  | normal flag =>
    cases flag with
    | true => rfl
    | false =>
      dsimp only [Bool.false_eq_true,ite_false]
      rw [sequence,read_eq]
      apply continue_eq; rintro ⟨answer,w⟩
      cases answer with
      | normal slot =>
        cases slot with
        | none => rfl
        | some x =>
          cases x with
          | primitive d =>
            dsimp only
            cases Harness.strict d (.text want) <;> rfl
          | _ => rfl
      | _ => rfl
  | _ => rfl

def send (v : Text) := reject (.done (.thrown (str v)))
def missing := reject (read false "e")
def discard (x : String) := catchAs x (.done (.normal none))

theorem sends (v : Text) : Implements (send v) (TryDelete.send v) :=
  reject_eq (fun _ => rfl)

theorem misses : Implements missing TryDelete.missing :=
  reject_eq (read_eq false "e")

theorem discards (name : String) (x : V) :
    Implements (discard name x) (TryDelete.discard name x) :=
  catchAs_eq (fun _ => rfl) name x

def Observed (p : TryDelete.Program) : Prop :=
  Trace (accept (send p.first) (catchAs "e" (inspect p.want))) initial () initial ∧
  Trace (accept (send p.second) (discard "e")) initial () initial ∧
  Trace missing initial (.thrown (.object 5)) initial ∧
  Trace (accept missing (discard "err")) initial () initial

theorem observed_iff : Observed p ↔ TryDelete.Observed p := by
  unfold Observed TryDelete.Observed
  rw [accept_iff (sends p.first) (catchAs_eq (inspect_eq p.want) "e"),
    accept_iff (sends p.second) (discards "e"),accept_iff misses (discards "err"),
    Trace,trace_iff,misses initial]

theorem check_iff : check p = true ↔ Observed p :=
  TryDelete.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryDelete.Pass strict src := by
  constructor
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  TryDelete.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

end JsProof.Test262.TryDeleteComposition
