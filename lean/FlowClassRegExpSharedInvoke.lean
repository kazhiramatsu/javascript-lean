import FlowClassRegExpSharedRows

/-! Factor the symbolic unary call site from the receiver-specific invocation. The proof is parametric in an implementation that exposes all outcomes and its exact final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.ProtocolFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)
open RegExpMatch.AccessFlow (path path_effect resolves)
open RegExpArray.ArrayFlow (create create_effect)
open StringCast (Registry Frame Fields)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open Values (Text)

abbrev CallsPlan := Option Instance → Registry → V → V → OutcomeCode V

def Implements (p : CallsPlan) (spec : Semantics) :=
  ∀ {src ms h v arg out t}, Runs machine (p src ms v arg) h out t ↔ spec src ms h v arg (out,t)

def row (k : Kind) (p : CallsPlan) (slot : Slot) (ms : Registry) (r : Row) : Code Unit :=
  (receiver k slot r.target).bind fun (src,v) =>
  (operand slot r.arg).bind fun arg =>
    (p src ms v arg).bind (observe r.expected)

variable {p : CallsPlan} {spec : Semantics}

theorem row_iff (ok : Implements p spec) {k slot ms r h t} :
    Runs machine (row k p slot ms r) h () t ↔ Step k spec slot ms h r t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨⟨src,v⟩,u,prepared,next⟩
    obtain ⟨arg,w,first,called⟩ := Runs.bind_iff.mp next
    obtain ⟨a,eq⟩ := operand_iff.mp first
    subst w
    obtain ⟨out,_,invoked,seen⟩ := Runs.bind_iff.mp called
    exact ⟨src,v,_,arg,_,receiver_iff.mp prepared,a,ok.mp invoked,observe_iff.mp seen⟩
  rintro ⟨src,v,u,arg,⟨out,w⟩,prepared,a,invoked,seen⟩
  exact ⟨(src,v),u,receiver_iff.mpr prepared,Runs.bind_iff.mpr
    ⟨arg,u,operand_iff.mpr ⟨a,rfl⟩,Runs.bind_iff.mpr ⟨out,w,ok.mpr invoked,observe_iff.mpr seen⟩⟩⟩

theorem rows_iff (ok : Implements p spec) {k slot ms h xs t} :
    Runs machine (Flow.Series.compile (row k p slot ms) xs) h () t ↔
      Executed k spec slot ms h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons ((row_iff ok).mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,(row_iff ok).mpr one,ih.mpr tail⟩

def File (k : Kind) (p : CallsPlan) (script : Program) : Prop :=
  Complete script.localFields (fun slot ms => Flow.Series.compile (row k p slot ms) script.rows)

theorem file_iff (ok : Implements p spec) {k script} :
    File k p script ↔ Verified k spec script := by
  rw [File,complete_iff]
  exact ⟨fun ⟨slot,x,t,made,used⟩ => ⟨slot,x,t,made,(rows_iff ok).mp used⟩,
    fun ⟨slot,x,t,made,used⟩ => ⟨slot,x,t,made,(rows_iff ok).mpr used⟩⟩

end JsProof.Test262.RegExpProtocol.ProtocolFlow
