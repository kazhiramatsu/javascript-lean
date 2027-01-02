import Test262SyncEvalParams
import FlowLinearGuard

/-!
Construct a new activation from the actual global slot. Parse the eval
text, perform declaration instantiation, and only then allocate a caller
cell and capture its environment. A collision returns before either
mutation. Unsupported source cannot masquerade as a SyntaxError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ParamEval
open Test262 Test262.SyncEvalParams
open Test262.AsyncEvalParams.Inner (Declaration)
open Flow (Runs)
open Flow.Linear (Code machine require require_iff fetch)
variable {s t u : SyncEvalParams.Store} {target : Target} {d : Declaration} {g : Global}
  {a : SyncEvalParams.Arrow} {b : SyncEvalParams.Block} {p : SyncEvalParams.Program}
  {e : Entry} {r : Receipt}

def activate (f : Target) (decl : Declaration) : Code SyncEvalParams.Store Entry :=
  .read fun old =>
    let fresh := f.start old.global
    .write fresh <|
      match f.place decl.name with
      | .isolated => .blocked "isolated declarations are unsupported"
      | .syntaxError => .done .syntaxError
      | .caller =>
        .write (fresh.allocate decl) <| .read fun live =>
          .write (live.capture f) (.done f.ready)

theorem activate_iff : Runs machine (activate target d) s e t ↔
    target.call d s.global = some ⟨e,t⟩ := by
  rw [activate,Runs.read_iff,Runs.write_iff,Target.call]
  cases target.place d.name with
  | isolated => constructor <;> intro no <;> cases no
  | syntaxError =>
    rw [Runs.done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; rfl
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
  | caller =>
    rw [Runs.write_iff,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; rfl
    · intro ok; cases ok; exact ⟨rfl,rfl⟩

theorem collision :
    Runs machine (activate target d) s .syntaxError t ↔
    ScopeEval.Clash d.name.spelling target.interval ∧ t = target.start s.global :=
  activate_iff.trans (target.error_iff d s.global t)

theorem unchanged (ran : Runs machine (activate target d) s e t) :
    t.global = s.global := activation_global (activate_iff.mp ran)

def invoke (target : Target) : Code SyncEvalParams.Store Entry :=
  fetch (AsyncEvalParams.Inner.parse target.text) (activate target)

theorem invoke_iff : Runs machine (invoke target) s e t ↔
    target.invoke s.global = some ⟨e,t⟩ := by
  rw [invoke,Target.invoke]
  cases AsyncEvalParams.Inner.parse target.text with
  | none => constructor <;> intro no <;> cases no
  | some decl => exact activate_iff

theorem halted (ran : Runs machine (invoke target) s .syntaxError t) :
    ∃ decl, AsyncEvalParams.Inner.Parsed target.text decl ∧
      ScopeEval.Clash decl.name.spelling target.interval ∧
      t = target.start s.global ∧ t.caller = none ∧ t.saved = none := by
  obtain ⟨decl,inner,hit⟩ := Target.invoked (invoke_iff.mp ran)
  obtain ⟨clash,rfl⟩ := (target.error_iff ..).mp hit
  exact ⟨decl,inner,clash,rfl,rfl,rfl⟩

theorem missing (bad : AsyncEvalParams.Inner.parse target.text = none) :
    ¬ Runs machine (invoke target) s e t := by
  rw [invoke,bad]
  intro no
  cases no

end JsProof.JSCert.Registered.ParamEval
