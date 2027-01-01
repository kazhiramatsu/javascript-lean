import FlowRun
import FlowClassReturnInstall
import FlowClassReturnConstruct
import FlowClassReturnAssert
import Test262ClassReturnFacts

/-! Derived constructors, including iterator closure and try/finally,
    execute in the same VM as the declarations and subsequent assertions.
    All equivalences concern the already parsed classReturn language. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def program (p : Derived.Program) : Task Unit :=
  (prepare p).bind fun _ =>
  (start p.definition p.construction).bind fun _ =>
  assertions p.assertions

def Execution (p : Derived.Program) (t : State) : Prop := Evaluates (program p) seed () t

variable {p : Derived.Program} {s t u : State}

theorem execution_iff : Execution p t ↔
    ∃ initial result, Derived.prepare p = some initial ∧
      Started p.definition initial p.construction result ∧
      Derived.Verified result p.assertions t := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,more⟩
    obtain ⟨⟨⟩,_,created,checked⟩ := Runs.bind_iff.mp more
    exact ⟨_,_,prepare_iff.mp first,start_iff.mp created,assertions_iff.mp checked⟩
  · rintro ⟨_,_,first,created,checked⟩
    exact ⟨(),_,prepare_iff.mpr first,
      Runs.bind_iff.mpr ⟨(),_,start_iff.mpr created,assertions_iff.mpr checked⟩⟩

theorem unique (a : Execution p t) (b : Execution p u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

theorem append_checks {xs ys} :
    Evaluates (assertions (xs ++ ys)) s () t ↔
      ∃ mid, Evaluates (assertions xs) s () mid ∧ Evaluates (assertions ys) mid () t :=
  Flow.Series.trace_append

theorem duplicate_super {d : Definition} {parent id first}
    (present : d.parent = some parent) (already : s.self = some first)
    (ran : Evaluates (request parent) (s.note .superCall) id t) :
    s.env.h.node id = none ∧ t.self = some first ∧
      Evaluates (superCall d) s (.raised .repeated) t := by
  obtain ⟨fresh,kept,out⟩ := double_super present already
    ((request_iff _).mp (Flow.VM.execution_iff.mp ran))
  exact ⟨fresh,kept,Flow.VM.execution_iff.mpr ((superCall_iff _).mpr out)⟩

theorem cleanup_receiver {d ops handler block id}
    (returned : Evaluates (many (execute d) ops) s (.returned .undef) u)
    (cleaned : Evaluates (many (execute d) block) (u.note .finallyBody) .normal t)
    (bound : t.self = some id) :
    Evaluates (attempt d ⟨ops,handler,some block⟩) s (.returned .undef) t ∧
      finish t.self (.returned .undef) = .object id := by
  obtain ⟨ran,ok⟩ := finally_binds (handler := handler)
    ((ops_iff d ops).mp (Flow.VM.execution_iff.mp returned))
    ((ops_iff d block).mp (Flow.VM.execution_iff.mp cleaned)) bound
  exact ⟨Flow.VM.execution_iff.mpr ((attempt_iff _ _).mpr ran),ok⟩

def Success (p : Derived.Program) : Prop := p.valid = true ∧ ∃ t, Execution p t

theorem success_iff : Success p ↔ p.Success := by
  constructor
  · rintro ⟨valid,t,ran⟩
    obtain ⟨_,_,initial,created,tests⟩ := execution_iff.mp ran
    exact ⟨valid,_,_,t,initial,created,tests⟩
  · rintro ⟨valid,_,_,_,initial,created,tests⟩
    exact ⟨valid,_,execution_iff.mpr ⟨_,_,initial,created,tests⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Derived.lexAll strict effective ts ∧ Derived.parse ts = some p ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ Derived.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,ok⟩
    exact ⟨_,_,lex,parsed,success_iff.mpr ok⟩

end JsProof.Test262.Classes.ReturnFlow
