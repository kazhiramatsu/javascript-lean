import FlowTypedCtorIndexPath

/-! The index check and the overloaded view use the same conversion.
Both byte orders retain that value, including the call sequence for objects. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndexComposition
open TypedCtorIndex
open Objects.TypedArrays (Element)
open Objects.ArrayCallback.Dense (Table.atRow)
open TypedArrayStates (bufferId targetId)
open TypedArrayFamily (Factory Features address)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
variable {e : Element} {x : Values.Number} {r : Row} {p : TypedCtorIndex.Program}
  {i n : Nat} {b : Backing} {le : Bool}
open Objects.DataViews (toIndex)

def argument (p : TypedCtorIndex.Program) (e : Element) (le : Bool) (r : Row) :
    Code Unit Unit :=
  (numeric p.hooks r.input).bind fun value =>
  (expect ((toIndex value).toOption = some r.expected)).bind fun _ =>
  output e value r.expected le p.path

theorem index_iff : (toIndex x).toOption = some n ↔ toIndex x = .ok n := by
  cases toIndex x <;> constructor <;> intro h <;> cases h <;> rfl

theorem argument_iff : Trace (argument p e le r) () () () ↔
    ∃ value, Numeric p.hooks r.input value ∧ toIndex value = .ok r.expected ∧
      Trace (output e value r.expected le p.path) () () () := by
  rw [argument,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨value,⟨⟩,arg,last⟩
    obtain ⟨check,ran⟩ := followed.mp (Flow.VM.execution_iff.mpr last)
    exact ⟨value,numeric_iff.mp (Flow.VM.execution_iff.mpr arg),
      index_iff.mp (expect_iff.mp check),ran⟩
  · rintro ⟨value,arg,idx,ran⟩
    exact ⟨value,(),Flow.VM.execution_iff.mp (numeric_iff.mpr arg),
      Flow.VM.execution_iff.mp (followed.mpr ⟨expect_iff.mpr (index_iff.mpr idx),ran⟩)⟩

def row (p : TypedCtorIndex.Program) (e : Element) (le : Bool) (i : Nat) (r : Row) :
    Code Unit Unit :=
  (fields p.rows i r).bind fun _ =>
  require (p.path.indices r.input = true) (argument p e le r)

theorem row_iff : (∀ le, Trace (row p e le i r) () () ()) ↔ r.Executed p e i := by
  constructor
  · intro each
    obtain ⟨read,next⟩ := followed.mp (each false)
    obtain ⟨use,body⟩ := required.mp next
    obtain ⟨value,first,idx,_⟩ := argument_iff.mp body
    refine ⟨fields_iff.mp read,use,value,first,idx,output_iff.mp ?_⟩
    intro le
    obtain ⟨other,second,_,ran⟩ :=
      argument_iff.mp (required.mp (followed.mp (each le)).2).2
    have same := (TypedCtorIndex.numeric_iff.mpr second).symm.trans
      (TypedCtorIndex.numeric_iff.mpr first)
    cases same
    exact ran
  · rintro ⟨read,use,value,first,idx,ran⟩ le
    exact followed.mpr ⟨fields_iff.mpr read,required.mpr ⟨use,argument_iff.mpr
      ⟨value,first,idx,output_iff.mpr ran le⟩⟩⟩

def extra (e : Element) : Path → Option Fork → Code Unit Unit
  | .offset b,some f =>
    (expect (ArrayScripts.primitiveNumber (.flag true) = some (.ofNat 1))).bind fun _ =>
    TypedCtorBufferComposition.body false e (f.check e b)
  | .count,none | .explicit _,none => .done ()
  | _,_ => .blocked "unexpected trailing alignment check"

theorem extra_iff {path : Path} {fork : Option Fork} :
    Trace (extra e path fork) () () () ↔ Extra e path fork := by
  cases path <;> cases fork <;> first
    | exact ⟨fun _ => True.intro,fun _ => .refl⟩
    | exact ⟨fun h => (by cases Flow.VM.execution_iff.mp h),False.elim⟩
    | rw [extra,followed,expect_iff,TypedCtorBufferComposition.body_iff]
      exact Iff.rfl

end JsProof.Test262.TypedCtorIndexComposition
