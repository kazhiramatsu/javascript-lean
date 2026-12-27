import Test262WriteParse

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
A successful source judgement exhibits each preparation, the actual
normal or exceptional completion, the observations in order, and the
last initialization. The check is exact on this transition system.
-/

theorem attempt_iff {strict helpers p s t} :
    (attempt strict helpers p).run s = some (.ok (),t) ↔
    Observed (statementBody strict helpers p) s p.expected t := by
  rw [attempt]
  cases p.expected with
  | none =>
    constructor
    · exact .normal
    · intro h; cases h; assumption
  | some e =>
    rw [observed_iff]
    constructor
    · rintro ⟨u,h,rfl⟩; exact .caught h
    · intro h; cases h; exact ⟨_, by assumption, rfl⟩

structure Execution (strict helpers : Bool) (p : Program) (final : State) : Prop where
  accepts : (!(strict && p.sloppyOnly)) = true
  complete : ∃ prepared previous checked,
    Sequence declaration (begin p) p.setup prepared ∧
    Observed (statementBody strict helpers p) prepared p.expected previous ∧
    Sequence (observe helpers) previous p.after checked ∧
    (finish p.pending).run checked = some (.ok (),final)

theorem require_iff {ok s t} : (require ok).run s = some (.ok (),t) ↔ ok = true ∧ s = t := by
  cases ok with
  | false => constructor <;> intro h; cases h; cases h.1
  | true =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl

theorem run_iff {strict helpers p final} :
    (run strict helpers p).run (begin p) = some (.ok (),final) ↔ Execution strict helpers p final := by
  rw [run,then_normal_iff]
  constructor
  · rintro ⟨start,mode,steps⟩
    obtain ⟨valid,rfl⟩ := require_iff.mp mode
    obtain ⟨s,setup,rest⟩ := then_normal_iff.mp steps
    obtain ⟨u,seen,more⟩ := then_normal_iff.mp rest
    obtain ⟨v,tests,last⟩ := then_normal_iff.mp more
    exact ⟨valid,s,u,v,sequence_iff.mp setup,attempt_iff.mp seen,sequence_iff.mp tests,last⟩
  · intro h
    obtain ⟨s,u,v,setup,seen,tests,last⟩ := h.complete
    exact ⟨_,require_iff.mpr ⟨h.accepts,rfl⟩,then_normal_iff.mpr
      ⟨_,sequence_iff.mpr setup,then_normal_iff.mpr ⟨_,attempt_iff.mpr seen,
      then_normal_iff.mpr ⟨_,sequence_iff.mpr tests,last⟩⟩⟩⟩

theorem Execution.unique {strict helpers p a b}
    (x : Execution strict helpers p a) (y : Execution strict helpers p b) : a = b := by
  cases (run_iff.mpr x).symm.trans (run_iff.mpr y)
  rfl

theorem checked_iff {strict helpers p} : Program.check p strict helpers = true ↔
    ∃ final, Execution strict helpers p final := by
  constructor
  · intro h
    rw [Program.check] at h
    cases exec : (run strict helpers p).run (begin p) with
    | none => rw [exec] at h; cases h
    | some r =>
      rcases r with ⟨v,final⟩
      cases v with
      | error => rw [exec] at h; cases h
      | ok u => exact ⟨final,run_iff.mp exec⟩
  · rintro ⟨t,h⟩
    rw [Program.check,run_iff.mpr h]

theorem modes_iff {p : Program} {modes helpers} : p.all modes helpers = true ↔
    ∀ strict, modes.includes strict = true → ∃ final, Execution strict helpers p final := by
  constructor
  · exact fun h strict req => checked_iff.mp (all_iff.mp h strict req)
  · exact fun h => all_iff.mpr (fun strict req => checked_iff.mpr (h strict req))

theorem source_scanned {body ts} (lexed : lexAll body = .ok ts) :
    Scanned false (bytes body) ts := by
  dsimp only [lexAll] at lexed
  cases h : scan ((bytes body).length+1) false (bytes body) with
  | none => rw [h] at lexed; cases lexed
  | some tokens =>
    rw [h] at lexed
    cases lexed
    exact scanned h

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p final, LexedWith lexAll strict effective ts ∧
    parse ts = some p ∧ Execution strict helpers p final

theorem pass {helpers : Bool} {src header body : String} {ts : Tokens} {p : Program}
    {modes : Modes} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : p.all modes helpers = true) (strict : Bool) (req : modes.includes strict = true) :
    Pass helpers strict (script strict src) := by
  obtain ⟨t,h⟩ := modes_iff.mp evaluated strict req
  exact ⟨ts,p,t,lexedWith lexAll bind comment tokenized strict,parsed,h⟩

end JsProof.Test262.Destructuring.Write
