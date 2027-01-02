import JModelSyncParamBody

/-!
Preserve the actual post-call store as well as the observable receipt.
A syntax error cannot reach the body. The body checks the lexical
binding and saved closure after declaration initialization.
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

def runArrow (a : SyncEvalParams.Arrow) (b : SyncEvalParams.Block) :
    Code SyncEvalParams.Store Receipt :=
  require (a.position = .absent) <|
    fetch (AsyncEvalParams.Inner.parse a.text) fun d =>
      require (d.name = .arguments) <|
        (activate (.arrow a) d).bind fun entry =>
          require (entry = .ordinaryBody) (body b)

theorem run_iff :
    Runs machine (runArrow a b) s r t ↔
      a.position = .absent ∧ ∃ rhs,
        AsyncEvalParams.Inner.parse a.text = some ⟨.arguments,rhs⟩ ∧
        b.count (Cell.initialize rhs) a.captures = some r ∧
        (scope s.global (Cell.initialize rhs) a.captures).enter b.binding = t := by
  rw [runArrow,require_iff]
  apply and_congr_right
  intro pos
  cases read : AsyncEvalParams.Inner.parse a.text with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,eq,_⟩; cases eq
  | some d =>
    obtain ⟨name,rhs⟩ := d
    rw [fetch,require_iff]
    constructor
    · rintro ⟨same,steps⟩
      change name = .arguments at same
      subst name
      obtain ⟨entry,state,act,tail⟩ := Runs.bind_iff.mp steps
      have eq := (arrow_started a rhs s.global pos).symm.trans (activate_iff.mp act)
      cases eq
      obtain ⟨receipt,final⟩ := body_iff.mp (require_iff.mp tail).2
      rw [SyncEvalParams.Block.ran] at receipt
      exact ⟨rhs,rfl,receipt,final⟩
    · rintro ⟨_,eq,receipt,final⟩
      cases eq
      refine ⟨rfl,Runs.bind_iff.mpr ⟨_,_,activate_iff.mpr
        (arrow_started a rhs s.global pos),require_iff.mpr ⟨rfl,body_iff.mpr ⟨?_,final⟩⟩⟩⟩
      rw [SyncEvalParams.Block.ran]
      exact receipt

theorem finished (run : Runs machine (runArrow a b) s r t) :
    a.finish b s.global = some (r,t.global) ∧ t.global = s.global := by
  obtain ⟨pos,rhs,read,count,rfl⟩ := run_iff.mp run
  rw [a.finished b s.global rhs pos read,count,(body_lookup ..).2.2]
  exact ⟨rfl,rfl⟩

theorem expected :
    a.Expected b ↔ ∃ t, Runs machine (runArrow a b) s b.completed t := by
  constructor
  · rintro ⟨pos,rhs,read,ok⟩
    exact ⟨_,run_iff.mpr ⟨pos,rhs,read,b.completed_exact _ _ ok,rfl⟩⟩
  · rintro ⟨_,run⟩
    obtain ⟨pos,rhs,read,count,_⟩ := run_iff.mp run
    exact ⟨pos,rhs,read,(b.count_iff ..).mp ⟨_,count,rfl⟩⟩

theorem accepted (run : Runs machine (runArrow a b) s r t) (ok : r.Accepted) :
    r = b.completed ∧ a.Expected b := by
  obtain ⟨pos,rhs,read,count,_⟩ := run_iff.mp run
  have pass := (b.count_iff ..).mp ⟨r,count,ok⟩
  exact ⟨Option.some.inj (count.symm.trans (b.completed_exact _ _ pass)),pos,rhs,read,pass⟩

end JsProof.JSCert.Registered.ParamEval
