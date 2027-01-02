import JModelSyncParamCall

/-!
The verifier accepts an observed SyntaxError only when the harness
asks for that constructor. A successful assertion yields the complete
receipt with count one. Both paths recheck the original global slot.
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

abbrev Answer := Option Receipt
variable {v : Answer} {err : AsyncEvalParams.Constructor}

def catchSyntax (target : Target) (err : AsyncEvalParams.Constructor) :
    Code SyncEvalParams.Store Answer :=
  .read fun old => require (target.before old.global) <|
    (invoke target).bind fun entry =>
    require (entry = .syntaxError) <| require (err = .syntax) <|
    .read fun last => require (target.after old.global last.global) (.done none)

theorem caught :
    Runs machine (catchSyntax target err) s v t ↔
    target.before s.global = true ∧ target.Expected err ∧ v = none ∧ t = target.start s.global := by
  rw [catchSyntax,Runs.read_iff,require_iff]
  apply and_congr_right
  intro pre
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨entry,live,hit,tail⟩
    obtain ⟨rfl,want,probe⟩ := (and_congr Iff.rfl require_iff).mp (require_iff.mp tail)
    rw [Runs.read_iff,require_iff,Runs.done_iff] at probe
    obtain ⟨_,rfl,rfl⟩ := probe
    have call := invoke_iff.mp hit
    unfold Target.invoke at call
    obtain ⟨decl,read,act⟩ := AsyncEdge.bind_some call
    obtain ⟨clash,eq⟩ := (target.error_iff ..).mp act
    exact ⟨⟨want,decl,read,clash⟩,rfl,eq⟩
  · rintro ⟨⟨rfl,decl,read,clash⟩,rfl,rfl⟩
    refine ⟨.syntaxError,target.start s.global,invoke_iff.mpr ?_,
      require_iff.mpr ⟨rfl,require_iff.mpr ⟨rfl,Runs.read_iff.mpr
        (require_iff.mpr ⟨final_probe _ _ pre,.done⟩)⟩⟩⟩
    rw [Target.invoke,read]
    exact target.skipped decl s.global clash

def normal (a : SyncEvalParams.Arrow) (b : SyncEvalParams.Block) :
    Code SyncEvalParams.Store Answer :=
  .read fun old => (runArrow a b).bind fun row =>
    require (row.stop = .complete) <| .read fun last =>
      require ((Target.arrow a).after old.global last.global) (.done (some row))

theorem normal_iff : Runs machine (normal a b) s v t ↔
    Runs machine (runArrow a b) s b.completed t ∧ v = some b.completed := by
  rw [normal,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨row,live,ran,tail⟩
    rw [require_iff,Runs.read_iff,require_iff,Runs.done_iff] at tail
    obtain ⟨ok,_,rfl,rfl⟩ := tail
    cases (accepted ran ok).1
    exact ⟨ran,rfl⟩
  · rintro ⟨ran,rfl⟩
    refine ⟨_,_,ran,require_iff.mpr ⟨rfl,Runs.read_iff.mpr (require_iff.mpr ⟨?_,.done⟩)⟩⟩
    rw [(finished ran).2]
    exact final_probe _ _ rfl

def program : SyncEvalParams.Program → Code SyncEvalParams.Store Answer
  | .catches f error => catchSyntax f error
  | .runs params block => normal params block

theorem unchanged_global (ran : Runs machine (program p) s v t) : t.global = s.global := by
  cases p with
  | catches =>
    obtain ⟨_,_,_,rfl⟩ := caught.mp ran
    rfl
  | runs => exact (finished (normal_iff.mp ran).1).2

theorem observed :
    p.observe s.global = true ↔ ∃ v t, Runs machine (program p) s v t := by
  rw [SyncEvalParams.Program.observe_iff]
  cases p with
  | catches target err =>
    constructor
    · rintro ⟨pre,ok⟩; exact ⟨_,_,caught.mpr ⟨pre,ok,rfl,rfl⟩⟩
    · rintro ⟨_,_,ran⟩
      obtain ⟨pre,ok,_⟩ := caught.mp ran
      exact ⟨pre,ok⟩
  | runs params block =>
    constructor
    · rintro ⟨_,ok⟩
      obtain ⟨t,run⟩ := (expected (s := s)).mp ok
      exact ⟨_,t,normal_iff.mpr ⟨run,rfl⟩⟩
    · rintro ⟨_,_,ran⟩
      exact ⟨rfl,(expected (s := s)).mpr ⟨_,(normal_iff.mp ran).1⟩⟩

end JsProof.JSCert.Registered.ParamEval
