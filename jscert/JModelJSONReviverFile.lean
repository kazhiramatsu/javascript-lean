import JModelJSONReadRun
import Test262JSONReviver
import Test262JSONLocked

/-!
A normal recording callback returns the visited root and the names in
visit order. The throwing profile instead observes fresh error identity.
Locked targets preserve the refusal record, final descriptor and reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONReviverFile
open Test262 Objects
open AsyncMachine (Ends)
open JSONReadRun (Fresh)
open IsolatedRead (demand)

def Recording (p : JSONReviver.Program) :=
  Fresh p.source [] (JSONReviver.world p) (JSONReviver.Observed p.expected)

theorem recording {p} : Recording p ↔ JSONReviver.Verified p := JSONReadRun.fresh

theorem normal_order {p : JSONReviver.Program} {names}
    (e : p.expected = some names) (ok : Recording p) :
    ∃ root input h, JSONParsed.Parsed p.source (.normal root input) ∧
      Ends (JSONRevive.start (JSONReviver.world p input) 64 .es2025 0 root)
        (JSONReviver.initial input []) (.normal root) h ∧ h.extra.reverse = names := by
  obtain ⟨root,input,out,read,_,walk,seen⟩ := ok
  rw [e] at seen
  cases seen with
  | order reversed => exact ⟨_,_,_,read,walk.2,reversed⟩

theorem reviver {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {helper strict : Bool} {src : String} :
    JSONReviver.Pass helper strict src ↔
      Accepted sys s JSONReviver.lexAll JSONReviver.parse strict src
        (fun p => p.ordered = helper ∧ Recording p) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h,d⟩ => ⟨ts,p,l,r,h,recording.mpr d⟩,
    fun ⟨ts,p,l,r,h,d⟩ => ⟨ts,p,l,r,h,recording.mp d⟩⟩

def Lock (p : JSONLocked.Program) := ∃ reply,
  Ends (demand p.reply.eval) () reply () ∧
  Fresh p.source [] (JSONLocked.world p reply) (JSONLocked.Accepted p reply)

theorem lock {p} : Lock p ↔ JSONLocked.Verified p := by
  refine exists_congr fun d => and_congr ?_ JSONReadRun.fresh
  rw [IsolatedRead.trace,IsolatedRead.asked]

theorem refusal {p} (ok : Lock p) :
    ∃ d i input h o v, p.reply.eval = some d ∧
      Ends (JSONRevive.start (JSONLocked.world p d input) 64 .es2025 0 (.object i))
        (JSONReviver.initial input []) (.normal (.object i)) h ∧
      h.extra = [⟨i,p.target,.primitive d⟩] ∧ h.node i = some o ∧
      o.own (.string p.target) = some (.data v true true false) := by
  obtain ⟨d,eval,root,input,out,_,_,ran,post⟩ := ok
  rw [IsolatedRead.trace,IsolatedRead.asked] at eval
  cases post with
  | declined log node slot _ => exact ⟨d,_,_,_,_,_,eval,ran.2,log,node,slot⟩

theorem locked {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONLocked.Pass strict src ↔ Accepted sys s JSONLocked.lexAll JSONLocked.parse strict src Lock := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,lock.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,lock.mp d⟩⟩

end JsProof.JSCert.Registered.JSONReviverFile
