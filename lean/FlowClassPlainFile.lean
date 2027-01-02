import FlowClassPlainPrepare
import FlowClassPlainSessions

/-! Complete trace for direct replacement, including each protocol's
    result, stored heap and list of attempted callback positions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def program (p : Program) : Code (ResultTrace × ResultTrace) :=
  (entry p).bind fun x => sessions x p.expected

def Trace (p : Program) (a b : ResultTrace) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done (a,b)) a.heap)

theorem trace_iff {p a b} : Trace p a b ↔
    ∃ x h, Prepared p x h ∧ Invoked .es2025 x h a ∧ Invoked .tc39_3009 x h b ∧
      agrees p.expected a b := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,h,ready,pair⟩
    obtain ⟨lhs,rhs,ok,_⟩ := sessions_iff.mp pair
    exact ⟨x,h,entry_iff.mp ready,lhs,rhs,ok⟩
  rintro ⟨x,h,ready,lhs,rhs,ok⟩
  exact ⟨x,h,entry_iff.mpr ready,sessions_iff.mpr ⟨lhs,rhs,ok,rfl⟩⟩

def Complete (p : Program) := ∃ a b, Trace p a b

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨a,b,done⟩
    obtain ⟨x,h,init,rest⟩ := trace_iff.mp done
    exact ⟨x,h,init,a,b,rest⟩
  rintro ⟨x,h,init,a,b,rest⟩
  exact ⟨a,b,trace_iff.mpr ⟨x,h,init,rest⟩⟩

theorem check_iff {p} : Complete p ↔ check p = true := complete_iff.trans verified_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringReplacePlain.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
