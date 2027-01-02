import FlowClassStringTrimBody

/-! Resolve @@toPrimitive and toString in order before entering the selected implementation. A different method identity does not enter either implementation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes.TypesFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence insist insisting expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode allocate fire fires)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff First first_trim dispatch_iff)
open PrimitiveHome (key)

def invokeFirst (source : Source) (i : ObjectId) : OutcomeCode V :=
  (require i StringScripts.primitiveKey .undef).bind fun _ =>
  (require i Conversion.toStringKey (.object source.method)).bind fun _ =>
  .read fun h =>
    insist ((ops source i).conversion.callable h (.object source.method)) (body source i)

theorem access_iff {source : Source} {i h s t} :
    Runs machine (invokeFirst source i) h (.normal (.primitive (.text s))) t ↔
      First (ops source i) h i source.method s t := by
  rw [invokeFirst,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,masked,rest⟩
    obtain ⟨_,b,read,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨fn,last⟩ := insisting.mp (Runs.read_iff.mp tail)
    rw [Flow.Linear.runs_iff,body_effect] at last
    exact ⟨a,b,Objects.get_iff.mp (require_iff.mp masked),
      Objects.get_iff.mp (require_iff.mp read),fn,last⟩
  rintro ⟨a,b,mask,found,fn,called⟩
  refine ⟨(),a,require_iff.mpr (Objects.get_iff.mpr mask),.bind
    (require_iff.mpr (Objects.get_iff.mpr found)) (.read (insisting.mpr ⟨fn,?_⟩))⟩
  rw [Flow.Linear.runs_iff,body_effect]
  exact called

theorem first_iff {source : Source} {i h s t} :
    First (ops source i) h i source.method s t ↔
    ∃ a b, Get getter h i StringScripts.primitiveKey (.object i) 3 (.normal .undef,a) ∧
      Get getter a i Conversion.toStringKey (.object i) 3 (.normal (.object source.method),b) ∧
      Called source b i s t := by
  constructor
  · rintro ⟨a,b,mask,found,_,called⟩
    exact ⟨a,b,Objects.get_iff.mpr mask,Objects.get_iff.mpr found,called_iff.mp called⟩
  rintro ⟨a,b,mask,found,called⟩
  exact ⟨a,b,Objects.get_iff.mp mask,Objects.get_iff.mp found,callable source i b,
    called_iff.mpr called⟩

end JsProof.Test262.StringTrimTypes.TypesFlow
