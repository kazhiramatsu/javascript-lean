import FlowTypedSetCastResizePort
import FlowTypedStorageIndexed
import FlowTypedCtorNewData

/-! Retain the final heap while checking the return, accessor count,
conversion log and the length of the resized typed array. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCastResizeComposition
open TypedSetCastResize
open Flow.Linear (Code effect sequence fetch require isolate isolate_eq lookup_eq continue_eq)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open Values (Datum Number)
open Compound.BinaryArithmetic (sum)
open Objects (Completion Resizable.resize)
open Objects.TypedArrays.Transfer (End)
variable {p : TypedSetCastResize.Program} {h t : Local} {s u : State} {op : TypedSetCastResize.Op} {v : V}
  {z : End State}
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed required)
open TypedTransferPlans (run runs_iff)
open TypedSequencePlans (Eventually)

def setup (p : TypedSetCastResize.Program) : Code Unit Unit :=
  require (p.size ≤ p.maximum) <| require (p.maximum ≤ 10) <|
    require (p.count = p.cells.length) <| expect (p.count ≤ p.size)

def observe (p : TypedSetCastResize.Program) (z : End State) : Code Unit Unit :=
  require (z.phase = .result ∧ z.status = .normal) <|
    require (z.heap.extra.getter = 1 ∧ z.heap.extra.log.reverse = p.cells) <|
      require (p.cells.map label = p.log) <| expect ((state z.heap).record.length = some p.result.length)

def Trial (p : TypedSetCastResize.Program) (z : End State) :=
  (Eventually fun n => Trace ((setup p).bind fun _ =>
      run (port p) context p.machine p.heap .start n) () z ()) ∧
  Trace (observe p z) () () () ∧
  TypedStorage.Indexed (state z.heap).record true z.heap.extra.block.data p.result

theorem trial_iff : Trial p z ↔ Answer p z := by
  rw [Trial,observe,required,required,required,expect_iff,TypedStorage.indexed_iff]
  have init : Trace (setup p) () () () ↔ p.size ≤ p.maximum ∧ p.maximum ≤ 10 ∧
      p.count = p.cells.length ∧ p.count ≤ p.size := by
    rw [setup,required,required,required,expect_iff]
  constructor
  · rintro ⟨⟨n,all⟩,⟨ret,source,log,len⟩,xs⟩
    exact ⟨init.mp (followed.mp (all n (Nat.le_refl n))).1,
      (runs_iff (models p)).mp ⟨n,fun j le => (followed.mp (all j le)).2⟩,ret,source,log,len,xs⟩
  · intro a
    obtain ⟨n,all⟩ := (runs_iff (models p)).mpr a.flow
    exact ⟨⟨n,fun j le => followed.mpr ⟨init.mpr a.setup,all j le⟩⟩,
      ⟨a.complete,a.source,a.effects,a.size⟩,a.values⟩

def Checked (p : TypedSetCastResize.Program) := ∃ z, Trial p z

theorem checked_iff : Checked p ↔ Passed p := exists_congr fun _ => trial_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetCastResize.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetCastResize.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetCastResizeComposition
