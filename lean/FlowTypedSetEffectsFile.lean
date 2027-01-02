import FlowTypedSetEffectsVisits

/-! Tie the source checks, the actual transfer and the byte histories
to the same witness. Each observation is required to describe a prefix
of that particular run. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffectsComposition
open TypedSetEffects hiding Trace
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open Values (Datum)
open TypedSetGate.Id (first obj thrower)
open Objects.Assign (indexKey)
variable {h t : Memory} {p : TypedSetEffects.Program} {cut : Bool}
  {f : Factory} {e : Element} {z : End State}
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
open TypedArraySetup (factories)
open TypedStaticStore (record)
open TypedSetStoreComposition (replay replay_iff)
open Objects.DataViews (Admits)

def observe (p : TypedSetEffects.Program) (z : End State) : Code Unit Unit :=
  (expect (z.heap.extra.data.bad = false)).bind fun _ =>
    (Flow.Series.compile (fun m : Observation => expect (m.earlier z.heap.extra.edits = true))
      z.heap.extra.data.observations).bind fun _ => expect (answers p z = true)

theorem observe_iff : Trace (observe p z) () () () ↔ Observed p z := by
  rw [observe,followed,expect_iff,followed,TypedArrayVisits.each,expect_iff]
  exact ⟨fun ⟨good,all,test⟩ => ⟨good,fun m hit => expect_iff.mp (all m hit),test⟩,
    fun ok => ⟨ok.clean,fun m hit => expect_iff.mpr (ok.prior m hit),ok.answer⟩⟩

def Case (p : TypedSetEffects.Program) (z : End State) :=
  Flow.TypedTransfer.Execution (actions p) p.context (ops p) (initial p) .start z ∧
  Trace (observe p z) () () () ∧
  ∀ (flags : Features) half, Batch p z half (factories .mutable flags)

theorem case_iff : Case p z ↔ Executed p z := by
  rw [Case,Flow.TypedTransfer.execution_iff (models p),observe_iff]
  exact ⟨fun ⟨ran,obs,all⟩ => ⟨ran,obs,fun f b => batch_iff.mp (all f b)⟩,
    fun ok => ⟨ok.run,ok.observed,fun f b => batch_iff.mpr (ok.complete f b)⟩⟩

theorem snapshots {m : Observation} (ran : Case p z)
    (stored : Trace (TypedSetStoreComposition.buildBoth p.initial z.heap.extra.edits e f) () () ())
    (view : Extra p z f e) (seen : m ∈ z.heap.extra.data.observations) (le : Bool) :
    ∃ prior last,
      Trace (replay (record p.initial.length e f) le p.initial m.edits) [] () prior ∧
      Trace (replay (record p.initial.length e f) le p.initial z.heap.extra.edits) [] () last ∧
      ∀ pick, Admits pick last → Admits pick prior := by
  obtain ⟨old,last,s,t,preserve⟩ :=
    (case_iff.mp ran).snapshots (row_iff.mp ⟨stored,view⟩) seen le
  exact ⟨old,last,replay_iff.mpr s,replay_iff.mpr t,preserve⟩

def Checked (cut : Bool) (p : TypedSetEffects.Program) :=
  Trace (expect (p.family ≠ .all ∧ p.late = cut)) () () () ∧ ∃ z, Case p z

theorem checked_iff : Checked cut p ↔ Passed cut p := by
  rw [Checked,expect_iff,Passed,and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => case_iff))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked false p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetEffects.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetEffects.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetEffectsComposition
