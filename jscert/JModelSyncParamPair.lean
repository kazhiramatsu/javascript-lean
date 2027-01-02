import JModelSyncParamFile

/-!
Execute two default-parameter Scripts in sequence. Each invocation
creates its own local bindings. The shared global slot must satisfy
both entry conditions and is preserved at both boundaries. No second
execution is justified from the first certificate alone.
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

variable {first second : String} {q : SyncEvalParams.Program}

def both (p q : SyncEvalParams.Program) (s : SyncEvalParams.Store) :=
  p.target.before s.global = true ∧ q.target.before s.global = true

def pair (second : String) :=
  ReadProgram.link program SyncEvalParams.lexAll SyncEvalParams.parse (fun _ => program) second

def Final (q : SyncEvalParams.Program) (s : SyncEvalParams.Store)
    (result : Answer × SyncEvalParams.Program × Answer) (t : SyncEvalParams.Store) :=
  result.2.1 = q ∧ t.global = s.global

theorem pair_total (one : Verified first p) (two : Verified second q) :
    ReadProgram.Total SyncEvalParams.lexAll SyncEvalParams.parse (pair second) first p
      (both p q) (Final q) := by
  have live : ∃ s, both p q s :=
    ⟨{global := none},initial p.target,initial q.target⟩
  have call := ReadProgram.Total.restrict (domain := both p q)
    (result := fun s _ t => t.global = s.global) one live
    (fun _ valid => valid.1) (fun _ _ _ _ eq => eq)
  have linked := call.transfer two (fun s _ t pre eq => by rw [eq]; exact pre.2)
  refine linked.restrict live (fun _ h => h) ?_
  rintro _ _ _ _ ⟨same,mid,left,right⟩
  exact ⟨same,right.trans left⟩

theorem pair_execution (one : Verified first p) (two : Verified second q) (valid : both p q s) :
    ∃ x y mid t, ReadProgram.Trace (actual first) s (p,x) mid ∧
      ReadProgram.Trace (actual second) mid (q,y) t ∧
      mid.global = s.global ∧ t.global = s.global := by
  obtain ⟨⟨x,parsed,y⟩,t,trace,equal,last⟩ := (pair_total one two).all s valid
  change parsed = q at equal
  subst parsed
  obtain ⟨mid,left,right⟩ := ReadProgram.link_iff.mp trace
  exact ⟨x,y,mid,t,left,right,
    unchanged_global (Flow.VM.execution_iff.mp (ReadProgram.actual_iff.mp left).2),last⟩

def InOrder (mode : Bool) (src : String) (otherMode : Bool) (other : String) :=
  mode = false ∧ otherMode = false ∧
    ∃ h b k c p q, src = script mode (h ++ b) ∧ headerOK h = true ∧
      other = script otherMode (k ++ c) ∧ headerOK k = true ∧
      ReadProgram.Total SyncEvalParams.lexAll SyncEvalParams.parse (pair c) b p
        (both p q) (Final q)

theorem in_order {mode otherMode : Bool} {src other : String}
    (one : Source mode src) (two : Source otherMode other) : InOrder mode src otherMode other := by
  obtain ⟨sloppy,h,b,_,p,eq,header,_,_,left,_⟩ := one
  obtain ⟨also,k,c,_,q,same,comment,_,_,right,_⟩ := two
  exact ⟨sloppy,also,h,b,k,c,p,q,eq,header,same,comment,pair_total left right⟩

theorem caller_required (f : AsyncEvalParams.Function) (e : AsyncEvalParams.Constructor)
    (v : Objects.Value) (occupied : s.global = some v) :
    ¬ both p (.catches (.ordinary f) e) s := by
  intro valid
  have impossible := valid.2
  rw [occupied] at impossible
  cases impossible

end JsProof.JSCert.Registered.ParamEval
