import FlowTypedDefineSeriesAction

/-! The action trace handles physical state transitions. In addition,
a write must have the same answer for all surrounding heaps and
conversion hooks. The terminal image check pins the maximum size
omitted by the projection in the original indexed-write relation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineSeriesComposition
open TypedViewPlan TypedViewComposition TypedDefineSeries
open IteratorResize (Buffer Region Image)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {le : Bool} {b c : Block} {i v n : Nat} {s t : Buffer}
  {ctx : Context} {p : TypedDefineSeries.Program} {x : Slot} {r : Region}
open Objects.Properties (Hooks)
variable {op : Command} {hooks : Hooks Unit}

def Uniform (ctx : Context) (e : Element) (le : Bool) (b c : Block) : Command → Prop
  | .change _ | .observe _ => True
  | .put x i v expected =>
    ∃ r, locate ctx.layout x = some r ∧ Prepared e i v ctx.many ∧
      match expected with
      | .normal => Changed x r e le b i v true c
      | .typeError => Changed x r e le b i v false b
      | .rangeError => False

theorem step_iff (before : Image e le s b) (after : Image e le t c) :
    (Trace (action ctx e le hooks op) (s,b) () (t,c) ∧ Uniform ctx e le b c op) ↔
    Step ctx e le s b op t c := by
  cases op with
  | change n =>
    constructor
    · rintro ⟨did,_⟩
      obtain ⟨width,d,moved,eq⟩ := move_iff.mp did
      cases eq
      exact .resize width moved
    · intro old
      cases old with
      | resize width moved => exact ⟨move_iff.mpr ⟨width,_,moved,rfl⟩,True.intro⟩
  | observe xs =>
    constructor
    · rintro ⟨did,_⟩
      obtain ⟨values,eq⟩ := verify_iff.mp (Flow.VM.execution_iff.mpr
        (Runs.read_iff.mp (Flow.VM.execution_iff.mp did)))
      cases eq
      exact .compare (observed_iff.mp values)
    · intro old
      cases old with
      | compare seen => exact ⟨Flow.VM.execution_iff.mpr
          (.read (Flow.VM.execution_iff.mp (verify_iff.mpr ⟨observed_iff.mpr seen,rfl⟩))),True.intro⟩
  | put x i v expected =>
    cases expected with
    | rangeError =>
      constructor
      · rintro ⟨did,_⟩
        cases Flow.VM.execution_iff.mp did
      · intro old; cases old
    | typeError =>
      constructor
      · rintro ⟨did,r,found,input,applied⟩
        obtain ⟨key,_,eq⟩ := (put_iff found input applied).mp did
        change (s,b) = (t,c) at eq
        cases eq
        exact .refuse found key (prepared_iff.mp input) (changed_iff.mp applied)
      · intro old
        cases old with
        | refuse found key input applied =>
          have desc := prepared_iff.mpr input
          have change := changed_iff.mpr applied
          exact ⟨(put_iff found desc change).mpr ⟨key,(fun h => nomatch h),rfl⟩,
            _,found,desc,change⟩
    | normal =>
      constructor
      · rintro ⟨did,r,found,input,applied⟩
        obtain ⟨key,bound,eq⟩ := (put_iff found input applied).mp did
        cases congrArg Prod.fst eq
        exact .write found key (prepared_iff.mp input) (changed_iff.mp applied) (bound rfl)
      · intro old
        cases old with
        | write found key input applied bound =>
          have desc := prepared_iff.mpr input
          have change := changed_iff.mpr applied
          exact ⟨(put_iff found desc change).mpr
            ⟨key,fun _ => bound,congrArg (Prod.mk _) (same_limit before after)⟩,
            _,found,desc,change⟩

end JsProof.Test262.TypedDefineSeriesComposition
