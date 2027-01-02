import FlowAnnexEvalAction
import Test262AnnexEvalTrace

/-!
Compose statements with UpdateEmpty. The next continuation receives the
completion and world produced by the current instruction. An alternative
policy may inspect that world, but it cannot affect what the next statement
executes. Both variants admit a cut at any statement boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


variable {S A B C : Type} {action : C → Code S A} {advance : C → B → A → S → B}
  {left right : List C} {start result : B} {before after : S}

def series (action : C → Code S A) (advance : C → B → A → S → B) :
    List C → B → Code S B
  | [],prior => .done prior
  | c::cs,prior =>
    (action c).bind fun value =>
      .read fun s => series action advance cs (advance c prior value s)

theorem cons {c : C} :
    Trace (series action advance (c::left) start) before result after ↔
      ∃ v mid, Trace (action c) before v mid ∧
        Trace (series action advance left (advance c start v mid)) mid result after := by
  rw [series,bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    Flow.VM.execution_iff.trans (Flow.Runs.read_iff.trans Flow.VM.execution_iff.symm)

theorem append :
    Trace (series action advance (left ++ right) start) before result after ↔
      ∃ v mid, Trace (series action advance left start) before v mid ∧
        Trace (series action advance right v) mid result after := by
  induction left generalizing before start with
  | nil =>
    constructor
    · exact fun r => ⟨_,_,.refl,r⟩
    · rintro ⟨_,_,a,b⟩;obtain ⟨rfl,rfl⟩ := done_iff.mp a;exact b
  | cons c cs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨a,t,first,rest⟩
      obtain ⟨v,mid,more,last⟩ := ih.mp rest
      exact ⟨v,mid,cons.mpr ⟨a,t,first,more⟩,last⟩
    · rintro ⟨v,mid,first,last⟩
      obtain ⟨a,t,one,more⟩ := cons.mp first
      exact ⟨a,t,one,ih.mpr ⟨v,mid,more,last⟩⟩

theorem changePolicy {P : Type} (done : Trace (series action advance left start) before result after)
    (other : C → P → A → S → P) (next : P) :
    ∃ out, Trace (series action other left next) before out after := by
  induction left generalizing before start next with
  | nil =>
    cases (done_iff.mp done).2
    exact ⟨_,.refl⟩
  | cons c cs ih =>
    obtain ⟨v,t,one,rest⟩ := cons.mp done
    obtain ⟨out,last⟩ := ih rest (other c next v t)
    exact ⟨out,cons.mpr ⟨v,t,one,last⟩⟩

def carry (_ : Command) (prior v : Option V) (_ : State) := AnnexEval.carry prior v

def run (home : Home) := series (step home) carry

theorem run_eq (home : Home) (cs : AnnexEval.Code) (prior : Option V) (s : State) :
    effect (run home cs prior) s = AnnexEval.run home cs prior s := by
  unfold run
  induction cs generalizing prior s with
  | nil => rfl
  | cons c cs ih =>
    rw [series,sequence,step_eq,AnnexEval.run]
    apply continue_eq
    rintro ⟨v,t⟩
    exact ih _ t

theorem run_iff :
    Trace (run home cs prior) s value t ↔ AnnexEval.Trace home cs prior s (value,t) := by
  rw [Trace,trace_iff,run_eq,AnnexEval.run_iff]

theorem count_run (ok : Trace (run home cs prior) s value t) :
    t.checked = s.checked + AnnexEval.claims cs :=
  (run_iff.mp ok).count

end JsProof.Test262.AnnexEvalComposition
