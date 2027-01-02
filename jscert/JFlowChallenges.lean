import JFlowCallPolicy

/-!
An unprovable condition is inconclusive. A proof of its negation,
with a decision procedure for the preconditions, is evidence of a real
call outside its contract. No depth or trace is required from the user.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.CallPolicy
open JsProof.Flow JsProof.Flow.Conditions
open Frames Integers CallArguments Assembly Obligations
variable {m ds : Module} {cs : Contracts} {fn : Flow.Decl} {i n : Nat}
  {c : Flow.Contract} {s : World} {r : Val} {input : InputsByName}
  {args extra : List Val} {need : Prop}

variable {items : Collection m m} {allow : Request → World → Bool}

theorem denied_iff
    (hit : Module.entryAt (rows cs s.heap input items) i = some (args,need))
    (access : permit m cs (.invoke (i+1) r (args ++ extra)) s)
    (same : Agrees (guarded m cs) allow) :
    Policy.Denied (guarded m cs) (entryCall (i+1) r (args ++ extra)) s ↔ ¬need := by
  rw [Policy.denied_iff same]
  constructor
  · rintro ⟨q,u,site,no⟩ ok
    exact no ((visited_iff hit access).mp ok q u site)
  · intro bad
    obtain ⟨_,run⟩ := unrestricted _ hit r extra
    apply (Policy.denied_iff same).mp
    apply (Policy.refused_iff same run).mpr
    exact fun ran => bad ((checked_iff hit access).mpr ⟨_,_,ran⟩)

theorem violation_iff
    (hit : Module.entryAt (rows cs s.heap input items) i = some (args,need))
    (access : permit m cs (.invoke (i+1) r (args ++ extra)) s)
    (same : Agrees (guarded m cs) allow) :
    violation m cs (i+1) s r (args ++ extra) c .precondition ↔ ¬need :=
  (Policy.denied_iff same).symm.trans (denied_iff hit access same)

theorem inspection_iff
    (hit : Module.entryAt (rows cs s.heap input items) i = some (args,need))
    (access : permit m cs (.invoke (i+1) r (args ++ extra)) s)
    (same : Agrees (guarded m cs) allow) :
    ¬need ↔ ∃ q u d, ∀ n ≥ d,
      inspect (Flow.expand m) allow n (entryCall (i+1) r (args ++ extra)) s =
        .failed (.denied q u) :=
  (denied_iff hit access same).symm.trans (Policy.first same)

theorem denied_call {h : Heap} (ok : accepts n m = true)
    (hit : Module.entryAt (rows cs h input (collection ok)) i = some (args,need))
    (same : Agrees (guarded m cs) allow)
    (coverage : cs.map Flow.Contract.name = m.map Flow.Decl.name)
    (live : ∀ c ∈ cs, c.live m)
    (found : Module.functionAt m (i+1) = some fn)
    (exported : fn.exported = true)
    (listed : contractAt cs (i+1) = some c)
    (named : c.name = fn.name)
    (valid : admissible m h r (args ++ extra))
    (pre : c.pre h r (args ++ extra)) (no : ¬need) :
    Counterexample m cs (i+1) .precondition := by
  refine ⟨coverage,(closed ok).distinct,live,fn,c,h,r,args ++ extra,found,exported,
    listed,named,valid,pre,?_⟩
  have access := (permit_iff (s := ⟨h,[],.undef⟩) found listed named).mpr pre
  exact (violation_iff hit access same).mpr no

theorem wrong_answer {h : Heap} {out : Reply} (ok : accepts n m = true)
    (hit : Module.entryAt (predictions input (collection ok)) i = some (args,out))
    (coverage : cs.map Flow.Contract.name = m.map Flow.Decl.name)
    (live : ∀ c ∈ cs, c.live m)
    (found : Module.functionAt m (i+1) = some fn)
    (exported : fn.exported = true)
    (listed : contractAt cs (i+1) = some c)
    (named : c.name = fn.name)
    (valid : admissible m h r (args ++ extra))
    (pre : c.pre h r (args ++ extra)) (no : ¬ c.post h r (args ++ extra) out h) :
    Counterexample m cs (i+1) .postcondition := by
  exact ⟨coverage,(closed ok).distinct,live,fn,c,h,r,args ++ extra,found,exported,
    listed,named,valid,pre,out,⟨h,[],.undef⟩,execution ok hit _ r extra,no⟩

end JsProof.JSCert.FlowBridge.CallPolicy
