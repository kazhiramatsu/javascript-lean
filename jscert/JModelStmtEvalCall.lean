import JModelStmtProgram
import Test262StatementPairEval

/-!
Rescan the inner UTF-16 text and execute the recovered body. The
strictness inherited from the caller contributes no extra statement.
Convert an empty completion only when transferring the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairEval
open Test262 Test262.StatementPairEval
open GeneratorMeta (V num key str unpack repack)
open StatementPair (Frame Place)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPairEval.Program}
  {v : V} {strict : Bool} {src input : String} {text : Values.Text}
  {extra : Option Nat} {out : StatementPairEval.Outcome}

def direct (strict : Bool) (text : Values.Text) : Code StatementPair.Frame V :=
  fetch (AnnexConflict.rescan text) fun ts =>
  fetch (StatementPair.parse ts) fun body =>
    (PairRun.program (.direct strict) body).bind fun slot => .done (StatementPair.observe slot)

theorem called : Runs machine (direct strict text) s v t ↔
    StatementPairEval.Called strict text s v t := by
  rw [direct,fetching]
  constructor
  · rintro ⟨ts,scan,next⟩
    obtain ⟨code,parse,more⟩ := fetching.mp next
    obtain ⟨slot,u,run,done⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨code,slot,repack scan parse,PairRun.ran_iff.mp run,rfl⟩
  · rintro ⟨code,slot,read,run,rfl⟩
    obtain ⟨ts,scan,parse⟩ := unpack read
    exact ⟨ts,scan,fetching.mpr ⟨code,parse,Runs.bind_iff.mpr
      ⟨slot,t,PairRun.ran_iff.mpr run,.done⟩⟩⟩

theorem enabled (ok : Runs machine (direct strict text) s v t) (permission : Bool) :
    EvalResult.perform engine permission (site strict) (.primitive (.text text)) s =
      some (.normal v,t) ↔ permission = true := (called.mp ok).perform_iff permission

theorem direct_empty {a : StatementPair.Head} (empty : a.slot = none)
    (recover : StatementPairEval.recover text = some ⟨a,.block⟩)
    (run : Runs machine (direct strict text) s v t) : v = .undef := by
  obtain ⟨code,slot,read,ok,rfl⟩ := called.mp run
  cases Option.some.inj (read.symm.trans recover)
  have eq := ok.keep
  rw [eq,Place.prior,empty]
  rfl

end JsProof.JSCert.Registered.PairEval
