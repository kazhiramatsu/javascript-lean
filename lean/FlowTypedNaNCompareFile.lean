import FlowTypedNaNCompareReplay
import FlowTypedNaNInputs
import FlowTypedNaNRows
import Test262TypedNaNCompare

/-! Source-level comparison of assignment, defineProperty and fill.
The constructor loop validates its production of the sample view.
Every sampled row has an ordered byte run for every admissible policy. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow.Comparison
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCompare (Method control sample)
open TypedStaticStore (record layout)
open Objects.DataViews (Update)
open Objects.DataViews.Overlay (applyTo)
variable {m : Method} {c d : Objects.DataViews.History}
open TypedNaNCompare (Tokens lexAll parse verify Row precision)
open TypedArrayFactoryComposition (build build_iff)
open TypedArrayFamily (address)
open Objects.DataViews (zeros)
variable {p : TypedNaNCompare.Program}

def classify (e : Element) : Code Unit String :=
  Flow.Linear.fetch (precision (address .constructor e)) .done

structure Trial (p : TypedNaNCompare.Program) (e : Element) (f : Factory) (le : Bool) : Prop where
  kind : ∃ name, Trace (classify e) () name ()
  setup : ∃ w, Trace (build (.via p.size) e f) () w ()
  length : (sample p.method e f).length = some p.size
  bound : p.size = p.method.width
  counter : Counter p.method.width 0
  path : Path p.method e f le 0 zeros
  runs : ∀ policy, ∃ xs t, Recorded policy p.method e f le 0 zeros t xs

theorem trial_iff : Trial p e f le ↔ Row p e f le := by
  constructor
  · intro ok
    obtain ⟨name,kind⟩ := ok.kind
    obtain ⟨_,setup⟩ := ok.setup
    exact ⟨⟨name,(Flow.Linear.fetch_done.mp (Flow.VM.execution_iff.mp kind)).1⟩,
      (build_iff.mp setup).1,ok.length,ok.bound,counter_iff.mp ok.counter,path_iff.mp ok.path⟩
  · intro ok
    obtain ⟨name,kind⟩ := ok.precisionFound
    have path := path_iff.mpr ok.writes
    exact ⟨⟨name,Flow.VM.execution_iff.mpr (Flow.Linear.fetch_done.mpr ⟨kind,rfl⟩)⟩,
      ⟨_,build_iff.mpr ⟨ok.initialized,rfl⟩⟩,ok.length,ok.bound,
      counter_iff.mpr ok.counter,path,fun policy => recorded policy path⟩

def start (p : TypedNaNCompare.Program) (f : Factory) (e : Element) : Code Unit Unit :=
  (classify e).bind fun _ => (build (.via p.size) e f).bind fun _ => .done ()

theorem started (ok : Trial p e f le) : Trace (start p f e) () () () := by
  obtain ⟨_,kind⟩ := ok.kind
  obtain ⟨_,setup⟩ := ok.setup
  exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp kind,
    Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp setup,.done⟩⟩)

def Checked (p : TypedNaNCompare.Program) := Seeded ∧ Counter count 0 ∧
  ∀ (flags : Features) half le, Rows (fun e f => Trial p e f le) (start p)
    half (TypedArraySetup.factories .mutable flags)

theorem checked_iff : Checked p ↔ TypedNaNCompare.Passed p := by
  constructor
  · rintro ⟨seed,counted,all⟩
    exact ⟨seeded_iff.mp seed,counter_iff.mp counted,fun flags half le =>
      (rows_iff (fun _ _ => trial_iff) (fun _ _ => started)).mp (all flags half le)⟩
  · rintro ⟨seed,counted,all⟩
    exact ⟨seeded_iff.mpr seed,counter_iff.mpr counted,fun flags half le =>
      (rows_iff (fun _ _ => trial_iff) (fun _ _ => started)).mpr (all flags half le)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedNaNCompare.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedNaNCompare.passBoth bind comment lex read checked mode)

end JsProof.Test262.NaNFlow.Comparison
