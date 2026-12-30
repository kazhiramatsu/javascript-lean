import Test262UsingLoopInput
import ObjectGeneratorValidate

/-!
A single-yield synchronous generator. Generator.resume checks brand, receiver and execution state. The yielded resource and both writes use its retained lexical environment. The constructor and iterator protocol methods are pristine. The result object is projected onto its value/done pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingLoop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open Generator (Phase Resumed)

structure Cursor where
  address : ObjectId
  phase : Phase
  frame : Frame

def create (f : Frame) : Cursor :=
  let (id,h) := f.heap.allocate {}
  ⟨id,.suspendedStart,{f with heap:=h}⟩

def ops : Generator.Steps Unit Unit Cursor (Option V) where
  slot s i := if i = s.address then .present () s.phase () else .noState
  done s _ := some (.normal none,s)
  start s g :=
    match g.phase with
    | .suspendedStart => do
      let t ← snapshot beforeYield s.frame
      let v ← ResourceEffect.lookup t.env t.heap "resource"
      return (.normal (some v),⟨s.address,.suspendedYield,t⟩)
    | .suspendedYield => do
      let t ← snapshot resumed s.frame
      return (.normal none,⟨s.address,.completed,t⟩)
    | _ => none

def pull (s : Cursor) := Generator.resume ops s () (.object s.address)

theorem validate_here (s : Cursor) (ready : s.phase ≠ .executing) :
    Generator.validate (ops.slot s) () (.object s.address) =
      .normal (⟨s.address,s.phase,()⟩ : Generator.Located Unit) := by
  apply Generator.valid_iff.mpr
  refine ⟨rfl,?_,ready⟩
  change (if s.address = s.address then Generator.Slots.present () s.phase ()
    else .noState) = .present () s.phase ()
  exact ite_eq_left rfl

def Yielded (f : Frame) (i : ObjectId) (t : Frame) : Prop :=
  let s := create f
  Resumed ops s () (.object s.address) (.normal (some (.object i)),⟨s.address,.suspendedYield,t⟩) ∧
  Recorded beforeYield s.frame t ∧
  ResourceStack.Reads t.env.family t.heap t.env.scope "resource" (.object i)

def produce (f : Frame) : Option (ObjectId × Frame) := do
  let result ← pull (create f)
  let .normal (some (.object i)) := result.1 | none
  guard (result.2.phase = .suspendedYield)
  return (i,result.2.frame)

theorem yielded {f i t} (ok : produce f = some (i,t)) : Yielded f i t := by
  let s := create f
  let next := fun (u : Frame) => ResourceEffect.lookup u.env u.heap "resource"
  have eq : pull (create f) = (do
      let u ← snapshot beforeYield s.frame
      let v ← next u
      return (.normal (some v),⟨s.address,.suspendedYield,u⟩)) := by
    rw [pull,Generator.resume,validate_here _ (by intro bad; cases bad)]
    rfl
  obtain ⟨⟨r,c⟩,ran,rest⟩ := unpack ok
  have resumed := Generator.resume_iff.mp ran
  rw [eq] at ran
  obtain ⟨u,saved,rest1⟩ := unpack ran
  obtain ⟨v,value,last⟩ := unpack rest1
  cases last
  cases v <;> try cases rest; done
  obtain ⟨_,_,last⟩ := unpack rest
  cases last
  exact ⟨resumed,recorded saved,(ResourceEffect.looked_up value).2⟩

def paused (id : ObjectId) (f : Frame) : Cursor := ⟨id,.suspendedYield,f⟩

def finish (id : ObjectId) (f : Frame) : Option Frame := do
  let result ← pull (paused id f)
  let .normal none := result.1 | none
  guard (result.2.phase = .completed)
  return result.2.frame

def Completed (id : ObjectId) (f u : Frame) : Prop :=
  Resumed ops (paused id f) () (.object id) (.normal none,⟨id,.completed,u⟩) ∧
  Recorded resumed f u

theorem completed {id f u} (ok : finish id f = some u) : Completed id f u := by
  have eq : pull (paused id f) = (do
      let t ← snapshot resumed f
      return (.normal none,⟨id,.completed,t⟩)) := by
    rw [pull,Generator.resume,validate_here _ (by intro bad; cases bad)]
    rfl
  obtain ⟨⟨r,c⟩,ran,rest⟩ := unpack ok
  have done := Generator.resume_iff.mp ran
  rw [eq] at ran
  obtain ⟨t,saved,last⟩ := unpack ran
  cases last
  obtain ⟨_,_,last⟩ := unpack rest
  cases last
  exact ⟨done,recorded saved⟩

theorem exhausted (id : ObjectId) (f : Frame) :
    Resumed ops ⟨id,.completed,f⟩ () (.object id) (.normal none,⟨id,.completed,f⟩) := by
  apply Generator.resume_iff.mp
  rw [Generator.resume,validate_here ⟨id,.completed,f⟩ (by intro bad; cases bad)]
  rfl

end JsProof.Test262.UsingLoop
