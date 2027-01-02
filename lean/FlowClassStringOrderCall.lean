import FlowClassStringOrderProtocol
import FlowClassStringSplitBorrow

/-! The two call arguments can install conversion methods on different
    objects. The receiver and the protocol see all of their allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitOrder.OrderFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open PrimitiveHome (key)
open Values (Text Datum)

open StringSplit (initial)
open StringSplit.SplitFlow (prepare prepare_effect borrow_iff)
open StringCalls.ArgumentFlow (input input_effect)

def callMethod (ms : Methods) (r sep lim : V) : Code (Log × Result) :=
  (lookup r).bind fun _ => (gate ms r sep lim).bind fun _ => fallback ms r sep lim

theorem call_iff {ms h r sep lim log result t} :
    Runs machine (callMethod ms r sep lim) h (log,result) t ↔
      Applied ms h r sep lim log result ∧ log.heap = t := by
  rw [callMethod,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,read,rest⟩
    obtain ⟨_,w,route,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨steps,rfl⟩ := fallback_iff.mp last
    exact ⟨⟨u,w,StringEdition.listed _,lookup_iff'.mp read,gate_iff.mp route,steps⟩,rfl⟩
  rintro ⟨⟨u,w,_,read,route,steps⟩,rfl⟩
  exact ⟨_,_,lookup_iff'.mpr read,.bind (gate_iff.mpr route) (fallback_iff.mpr ⟨steps,rfl⟩)⟩

def invokeSplit (p : Program) : Code (Log × Result) :=
  (source [] p.separator).bind fun a =>
  (source a.2 p.limit).bind fun b =>
  (input p.receiver).bind fun v =>
  (prepare v p.target).bind fun _ => callMethod b.2 v a.1 b.1

theorem ran_iff {p log result t} :
    Runs machine (invokeSplit p) initial (log,result) t ↔ Ran p log result ∧ log.heap = t := by
  rw [invokeSplit,Runs.bind_iff]
  constructor
  · rintro ⟨⟨sep,a⟩,h,left,again⟩
    obtain ⟨⟨lim,b⟩,u,right,rest⟩ := Runs.bind_iff.mp again
    obtain ⟨v,w,recv,more⟩ := Flow.Linear.joined.mp rest
    rw [input_effect] at recv
    obtain ⟨_,y,install,last⟩ := Runs.bind_iff.mp more
    have ready := (Flow.Linear.Commands.exact_run (prepare_effect _ _ _)).mp install
    obtain ⟨called,rfl⟩ := call_iff.mp last
    exact ⟨⟨sep,h,a,lim,u,b,v,w,y,source_iff.mp left,source_iff.mp right,recv,
      borrow_iff.mp ready,called⟩,rfl⟩
  rintro ⟨⟨sep,h,a,lim,u,b,v,w,y,left,right,recv,install,called⟩,rfl⟩
  have inputRan : Runs machine (input p.receiver) u v w := by
    rw [Flow.Linear.runs_iff,input_effect,recv]
  exact ⟨(sep,a),h,source_iff.mpr left,.bind (source_iff.mpr right)
    (.bind inputRan (.bind ((Flow.Linear.Commands.exact_run (prepare_effect _ _ _)).mpr
      (borrow_iff.mpr install)) (call_iff.mpr ⟨called,rfl⟩)))⟩

end JsProof.Test262.StringSplitOrder.OrderFlow
