import FlowTypedCtorBackedBuffer
import FlowTypedCtorCopyResult
import FlowTypedCtorCopyRoster

/-! Every target in an inner table observes the same zero-initialized
source. The mutable and optional immutable helper factories are both
quantified. The ignored callback parameter never replaces the source. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBackedComposition
open TypedCtorBacked
open Flow.Linear (Code machine expansion effect sequence fetch isolate isolate_iff)
open Objects.TypedArrays (Element Witness)
open TypedArrayStates (bufferId)
open TypedArrayFamily (Factory Features address projection)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
open TypedArrayFactoryComposition (followed required)
open TypedIntrinsic (dispatch dispatches read read_iff)
open DataViewFlow (Trace)
variable {p : TypedCtorBacked.Program} {e d : Element} {n : Nat} {shared le : Bool}
  {w : Witness}
open TypedArrayVisits (rosterCheck rosterCheck_iff)
open TypedCtorCopyComposition (deliver deliver_iff)
open Objects.DataViews (zeros)
variable {flags : Features} {wide : Bool}

def copy (shared : Bool) (n : Nat) (e d : Element) (le : Bool) : Code Unit Unit :=
  (prototype d).bind fun _ =>
  (deliver (sample e n) d (n/e.bytes) le zeros).bind fun _ =>
  inspect shared (sample e n) d

theorem copy_iff (source : View shared n e) :
    Trace (copy shared n e d le) () () () ↔ Copy shared n e d le := by
  rw [copy,followed,prototype_iff,followed,deliver_iff (fun _ _ => rfl),inspect_iff]
  exact ⟨fun ⟨proto,result,buffer⟩ => ⟨source,proto,result,buffer⟩,
    fun h => ⟨h.targetPrototype,h.copy,h.buffer⟩⟩

theorem roster_bridge {P : Element → Prop} {fs : List Factory} :
    TypedSetContent.Roster (fun e _ => P e) (kinds wide) fs ↔
    TypedSpan.Every (fun _ => TypedArrayFamily.Visits P (kinds wide)) fs := by
  induction fs with
  | nil => exact ⟨fun _ => True.intro,fun _ => .done⟩
  | cons f rest ih =>
    constructor
    · intro run
      cases run with
      | next head tail => exact ⟨head,ih.mp tail⟩
    · exact fun h => .next h.1 (ih.mpr h.2)

def table (flags : Features) (wide : Bool) (op : Element → Code Unit Unit) :=
  rosterCheck (fun _ => op) (kinds wide) flags.factories

theorem table_iff {P : Element → Prop} {op : Element → Code Unit Unit}
    (one : ∀ e, Trace (op e) () () () ↔ P e) :
    Trace (table flags wide op) () () () ↔ roster flags wide P :=
  (rosterCheck_iff (ok:=fun e _ => P e) (fun _ => one)).trans roster_bridge

def outer (p : TypedCtorBacked.Program) (flags : Features) (le : Bool) (e : Element) :=
  (origin true p.bytes e).bind fun _ =>
    table flags p.wide fun d => copy true p.bytes e d le

theorem outer_iff : Trace (outer p flags le e) () () () ↔
    View true p.bytes e ∧ roster flags p.wide (fun d => Copy true p.bytes e d le) := by
  rw [outer,followed,origin_iff]
  exact and_congr_right fun ready => table_iff fun _ => copy_iff ready

def Checked (p : TypedCtorBacked.Program) :=
  p.expected = .ordinary ∧ ∀ flags le, Trace (table flags p.wide (outer p flags le)) () () ()

theorem checked_iff : Checked p ↔ Passed p :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => table_iff fun _ => outer_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorBacked.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorBacked.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorBackedComposition
