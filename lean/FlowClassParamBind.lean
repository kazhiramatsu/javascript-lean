import FlowClassParamRead

/-! Initialize parameter cells left to right. A failing initializer
    skips every later parameter while retaining prior updates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def choose (p : Formal) (arg : Item) : Code (Status Item) :=
  match p.init with
  | none => .done (.value arg)
  | some expr => if arg = .undef then initializer expr else .done (.value arg)

theorem choose_effect (p arg e) : effect (choose p arg) e = p.choose arg e := by
  rw [choose,Formal.choose]
  cases p.init with
  | none => rfl
  | some expr =>
    dsimp only
    by_cases eq : arg = .undef
    · rw [ite_eq_left eq,ite_eq_left eq]; exact init_effect ..
    rw [ite_eq_right eq,ite_eq_right eq]; rfl

theorem choice_iff {p arg e v t} :
    Runs machine (choose p arg) e v t ↔ Chosen p e arg v t := by
  rw [Flow.Linear.runs_iff,choose_effect]
  constructor
  · exact chosen
  · intro yes
    cases yes with
    | raw absent => rw [Formal.choose,absent]
    | provided ok => exact nonundefined ok _
    | defaulted init done => rw [defaulted init]; exact done

def bindAll : List Formal → List Item → Code (Status Unit)
  | [],_ => .done (.value ())
  | p::ps,args =>
    (choose p (supplied args)).bind fun
      | .raised kind => .done (.raised kind)
      | .value v => .read fun e =>
        .write (e.bind p.name v) (bindAll ps args.tail)

theorem bindings (ps args e) : effect (bindAll ps args) e = bindArgs e ps args := by
  induction ps generalizing args e with
  | nil => rfl
  | cons p ps ih =>
    rw [bindAll,sequence,choose_effect,bindArgs]
    cases p.choose (supplied args) e with
    | none => rfl
    | some pair =>
      rcases pair with ⟨status,m⟩
      cases status with
      | raised => rfl
      | value v => exact ih args.tail (m.bind p.name v)

theorem bound_iff {ps args e status t} :
    Runs machine (bindAll ps args) e status t ↔ Bound e ps args status t := by
  constructor
  · intro run
    rw [Flow.Linear.runs_iff,bindings] at run
    exact bound run
  · intro ok
    induction ok with
    | done => exact .done
    | stop earlier =>
      rw [bindAll,Flow.Runs.bind_iff]
      exact ⟨_,_,choice_iff.mpr earlier,.done⟩
    | next earlier _ ih =>
      rw [bindAll,Flow.Runs.bind_iff]
      exact ⟨_,_,choice_iff.mpr earlier,.read (.write ih)⟩

theorem omitted_iff {e ps status t} :
    Runs machine (bindAll ps []) e status t ↔ Runs machine (bindAll ps [.undef]) e status t := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,bindings,bindings,omitted]

theorem later_shadow (x y : String) (gs : Globals) (rest : List Formal) :
    let ps : List Formal := ⟨x,some (.atom (.localRef y))⟩ :: ⟨y,none⟩ :: rest
    let e := Env.enter gs ps
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (bindAll ps []) e)
      (Flow.VM.start (.done (.raised .reference)) e) := by
  intro ps e
  rw [Flow.Linear.trace_iff,bindings]
  exact later_reference x y gs rest

end JsProof.Test262.Defaults.ParameterFlow
