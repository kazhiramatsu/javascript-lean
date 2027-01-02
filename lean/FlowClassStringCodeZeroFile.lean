import FlowClassStringCodeZeroRead

/-! The equality test and the reciprocal evaluate their own inputs independently. A successful row preserves the initial heap for the next row. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeZero.ZeroFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringCodes (initial)
open StringCodeUnits (numberCall roundtrip)
open StringCodeUnits.UnitsFlow (project project_iff)
open Values (Text Datum Number)

def compareValue (d expected : Datum) : Code Unit :=
  expectTrue (Harness.strict d expected)

theorem compare_iff {d expected h t} :
    Runs machine (compareValue d expected) h () t ↔
      (!Harness.strict d expected) = false ∧ t = h := by
  rw [compareValue,(Confirms.test ..).run]
  cases Harness.strict d expected
  · constructor <;> rintro ⟨no,_⟩ <;> cases no
  exact ⟨fun y => ⟨rfl,y.2⟩,fun y => ⟨rfl,y.2⟩⟩

def command (r : Row) : Code Unit :=
  (readUnit r.first).bind fun a =>
  (compareValue a positive).bind fun _ =>
  (readUnit r.divisor).bind fun b =>
  (reciprocalPlan b).bind fun q =>
  compareValue q (.number r.expected)

theorem command_iff {r t} : Runs machine (command r) initial () t ↔ Passed r ∧ t = initial := by
  rw [command,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,one,next⟩
    obtain ⟨first,rfl⟩ := unit_iff.mp one
    obtain ⟨_,_,equal,next⟩ := Runs.bind_iff.mp next
    obtain ⟨eq,rfl⟩ := compare_iff.mp equal
    obtain ⟨b,_,two,next⟩ := Runs.bind_iff.mp next
    obtain ⟨second,rfl⟩ := unit_iff.mp two
    obtain ⟨q,_,division,test⟩ := Runs.bind_iff.mp next
    obtain ⟨quot,rfl⟩ := reciprocal_iff.mp division
    obtain ⟨agree,last⟩ := compare_iff.mp test
    exact ⟨⟨a,b,q,first,eq,second,quot,agree⟩,last⟩
  rintro ⟨⟨a,b,q,first,eq,second,quot,agree⟩,rfl⟩
  exact ⟨a,_,unit_iff.mpr ⟨first,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,compare_iff.mpr ⟨eq,rfl⟩,
      Runs.bind_iff.mpr ⟨b,_,unit_iff.mpr ⟨second,rfl⟩,
        Runs.bind_iff.mpr ⟨q,_,reciprocal_iff.mpr ⟨quot,rfl⟩,compare_iff.mpr ⟨agree,rfl⟩⟩⟩⟩⟩

def Complete (p : Program) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) initial) (Flow.VM.start (.done ()) initial)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  rw [Complete,Flow.VM.execution_iff]
  induction p with
  | nil => exact ⟨fun _ => .done,fun _ => .done⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,later⟩
      obtain ⟨ok,rfl⟩ := command_iff.mp one
      exact .more ok (ih.mp later)
    intro all
    cases all with
    | more ok later => exact ⟨_,command_iff.mpr ⟨ok,rfl⟩,ih.mpr later⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCodeZero.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCodeZero.ZeroFlow
