import FlowFrameTrace

/-! Full-source replay uses the existing split lexical certificate.
The trace for each array invocation keeps the method's result, the
post-state and every probe event at the original event budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)
open Flow.Callback.Entry (Account Change includeHeap)
open Flow.Linear (store store_read store_write store_require store_lookup)
open Objects (ObjectId Key)

theorem invocation_trace {strict : Bool} {fs : Table} {c : Call} {s t : World}
    {out : Objects.Completion V} :
    Flow.VM.Trace (Flow.Callback.Entry.machine (run strict)).expand
      (Flow.VM.start (invoke strict fs c) s) (Flow.VM.start (.done out) t) ↔
      ∃ r fn h tr, c.request fs s.heap = some (r,fn,h) ∧
        Objects.ArrayCallback.Executes (ops strict fn) h r tr ∧
        tr.events.length ≤ SearchScripts.budget ∧ tr.result = out ∧
        t = ⟨tr.heap,tr.events.reverse ++ s.log⟩ := by
  rw [Flow.VM.execution_iff,invoke,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,fn⟩,u,first,last⟩
    obtain ⟨h,req,rfl⟩ := Flow.Linear.Port.runs.mp first
    change effect (request fs c) s.heap = _ at req
    rw [request_eq] at req
    obtain ⟨⟨r',fn',h'⟩,hit,eq⟩ := Objects.Assign.map_some req
    cases eq
    obtain ⟨tr,ok⟩ := (Flow.Callback.Entry.invoke_iff (implemented strict fn)).mp last
    exact ⟨_,_,_,tr,hit,ok⟩
  · rintro ⟨r,fn,h,tr,hit,run,room,result,world⟩
    refine ⟨(r,fn),⟨h,s.log⟩,Flow.Linear.Port.runs.mpr ⟨h,?_,rfl⟩,
      (Flow.Callback.Entry.invoke_iff (implemented strict fn)).mpr ⟨tr,run,room,result,world⟩⟩
    change effect (request fs c) s.heap = _
    rw [request_eq,hit]; rfl

def Completes (strict : Bool) (ss : List Statement) : Prop :=
  ss.any usesCallback = true ∧ ss.any asserts = true ∧ ∃ final, Script strict ss final

theorem completes_iff {strict : Bool} {ss : List Statement} :
    Completes strict ss ↔ FrameScripts.Completes strict ss := by
  constructor
  · rintro ⟨any,checks,⟨t,seen⟩,ran⟩
    obtain ⟨fs,h,ready,trace⟩ := script_iff.mp ran
    exact ⟨any,checks,fs,h,t,ready,(trace_iff []).mp ⟨seen,trace⟩⟩
  · rintro ⟨any,checks,fs,h,t,ready,steps⟩
    obtain ⟨seen,trace⟩ := (trace_iff []).mpr steps
    exact ⟨any,checks,⟨t,seen⟩,script_iff.mpr ⟨fs,h,ready,trace⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (FrameScan.lexCut a b) strict effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Completes strict ss

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ FrameScripts.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,ss,lex,read,nonempty,ok⟩
    exact ⟨a,b,ts,ss,lex,read,nonempty,completes_iff.mp ok⟩
  · rintro ⟨a,b,ts,ss,lex,read,nonempty,ok⟩
    exact ⟨a,b,ts,ss,lex,read,nonempty,completes_iff.mpr ok⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : FrameScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  pass_iff.mpr (FrameScripts.pass_cut bind comment tokens parsed nonempty ok strictMode)

end JsProof.Test262.FrameComposition
