import FlowTypedStaticMapRead
import FlowTypedSequenceLoop

/-! The strict and sloppy passes replay the same parsed input with
distinct this-binding rules. The complete ordered map log is matched
before validating the resulting typed-array contents. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMapComposition
open TypedStaticMap
open TypedStaticValues (State Memory mapId Supported)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays.Species (number)
open TypedArrayStates (target)
open Flow.Linear (Code machine effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedArrayFactoryComposition (followed required)
variable {p : TypedStaticMap.Program} {s : Bool} {h t : Memory} {v self : V}
  {e : Element} {z : End State} {i : Nat} {args : List V}
open TypedSequencePlans (Loop loop_iff Eventually finish)
open TypedStaticValuesComposition (Images images_iff Allocated allocated_iff)
open TypedCtorNewComposition (expect expect_iff)

def post (p : TypedStaticMap.Program) (s : Bool) (z : End State) : Code Unit Unit :=
  require (z.heap.extra.made = true) <| require (z.heap.extra.bad = false) <|
  require (z.status = .normal target) <| require (z.phase = .result) <|
  require (z.heap.extra.raw.length = p.slots.length) <|
  require (z.heap.extra.mapped = frames (p.bound s) p.slots 0) <|
    expect (Objects.Iteration.Indexed.read z.heap resultId lengthKey =
      some (number p.expected.length))

theorem post_iff : Trace (post p s z) () () () ↔ Correct p s z := by
  rw [post,required,required,required,required,required,required,expect_iff]

def Side (p : TypedStaticMap.Program) (s : Bool) (z : End State) (e : Element) :=
  Resolved p s ∧ Trace (post p s z) () () () ∧
  Supported p.base z.heap e ∧ Allocated p.base z.heap e ∧
  (∃ xs, Images p.base z.heap e xs) ∧
  readFields z.heap [(resultId,lengthKey,number p.expected.length)] ∧ Rows z.heap 0 p.expected

theorem verified_iff :
    (Eventually (fun n => Trace (step p s n e) () (finish z) ()) ∧ Side p s z e) ↔
    Verified p s z e := by
  have image : (∃ xs, Images p.base z.heap e xs) ↔
      ∃ xs, TypedStaticValues.Views p.base z.heap e xs := exists_congr fun _ => images_iff
  rw [Side,step_iff,resolved_iff,post_iff,allocated_iff,image,field_one,rows_iff]
  exact ⟨fun ⟨exec,access,done,ok,alloc,cols,count,obs⟩ => ⟨access,exec,done,ok,alloc,cols,count,obs⟩,
    fun v => ⟨v.execute,v.resolved,v.completed,v.support,v.allocated,v.physical,v.count,v.results⟩⟩

def Checked (p : TypedStaticMap.Program) (s : Bool) : Prop :=
  ∃ z, ∀ half, Loop (step p s) (fun _ => finish z) (Side p s z) (p.family.elements half)

theorem checked_iff : Checked p s ↔ Passed p s :=
  exists_congr fun _ => forall_congr' fun _ => loop_iff (fun _ => verified_iff)

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedStaticMap.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passOne {raw header body : String} {ts : Tokens} {mode : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verifyMode mode p = true) : Pass mode (script mode raw) :=
  pass_iff.mpr (TypedStaticMap.passOne bind comment lex parsed ok)

theorem passBoth {raw header body : String} {ts : Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode raw) :=
  pass_iff.mpr (TypedStaticMap.passBoth bind comment lex parsed ok mode)

end JsProof.Test262.TypedStaticMapComposition
