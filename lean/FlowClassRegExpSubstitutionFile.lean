import FlowClassRegExpSharedRows
import FlowClassRegExpReplace
import Test262RegExpSubstitution

/-! Compile a complete replacement file. Both arguments are evaluated only after the callee and receiver have been determined. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSubstitution.SubstitutionFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringCast (Registry)
open RegExpProtocol (Slot Instance)
open RegExpProtocol.ProtocolFlow (receiver receiver_iff operand operand_iff observe observe_iff
  matcher matcher_models)

def invoke (src : Option Instance) (ms : Registry) (v a b : V) : OutcomeCode V :=
  Flow.ReplacementSchedule.replace (matcher src ms) fire (RegExpMatches.ops src ms)
    RegExpReplace.unboxed budget v a b

theorem invoke_iff {src ms v a b h out t} :
    Runs machine (invoke src ms v a b) h out t ↔
      Applied (RegExpMatches.ops src ms) h v a b (out,t) :=
  Flow.ReplacementSchedule.executed (lib := RegExpMatches.ops src ms) (matcher_models src ms) fires

def row (slot : Slot) (ms : Registry) (r : Row) : Code Unit :=
  (receiver .replace slot r.target).bind fun (src,v) =>
  (operand slot r.arg).bind fun arg =>
  (operand slot r.replacement).bind fun replacement =>
  (invoke src ms v arg replacement).bind (observe r.expected)

theorem row_iff {slot ms r h t} :
    Runs machine (row slot ms r) h () t ↔ Step slot ms h r t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨⟨src,v⟩,u,prepared,next⟩
    obtain ⟨arg,_,first,next⟩ := Runs.bind_iff.mp next
    obtain ⟨repl,_,second,called⟩ := Runs.bind_iff.mp next
    obtain ⟨a,e1⟩ := operand_iff.mp first
    obtain ⟨b,e2⟩ := operand_iff.mp second
    subst_vars
    obtain ⟨out,_,invoked,seen⟩ := Runs.bind_iff.mp called
    exact ⟨src,v,_,arg,repl,_,receiver_iff.mp prepared,a,b,invoke_iff.mp invoked,
      observe_iff.mp seen⟩
  rintro ⟨src,v,u,arg,repl,⟨out,w⟩,prepared,a,b,invoked,seen⟩
  exact ⟨(src,v),u,receiver_iff.mpr prepared,Runs.bind_iff.mpr
    ⟨arg,u,operand_iff.mpr ⟨a,rfl⟩,Runs.bind_iff.mpr ⟨repl,u,operand_iff.mpr ⟨b,rfl⟩,
      Runs.bind_iff.mpr ⟨out,w,invoke_iff.mpr invoked,observe_iff.mpr seen⟩⟩⟩⟩

theorem rows_iff {slot ms h xs t} :
    Runs machine (Flow.Series.compile (row slot ms) xs) h () t ↔ Executed slot ms h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

def Complete (p : Program) : Prop :=
  RegExpProtocol.ProtocolFlow.Complete p.localFields
    (fun slot ms => Flow.Series.compile (row slot ms) p.rows)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [Complete,RegExpProtocol.ProtocolFlow.complete_iff]
  exact ⟨fun ⟨slot,x,t,made,used⟩ => ⟨slot,x,t,made,rows_iff.mp used⟩,
    fun ⟨slot,x,t,made,used⟩ => ⟨slot,x,t,made,rows_iff.mpr used⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpSubstitution.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpSubstitution.SubstitutionFlow
