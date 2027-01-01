import FlowTemporalChainSegment

/-!
Compute a changing receiver through a sequence of field edits.
Only ordinary successful updates may continue. The computation uses
the actual field merge and the next fresh object identity, followed
by the assignment to the edit's own variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

abbrev Image (S : Type) := ObjectId × DateValue × Env × World S × Calendars

def perform (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (x : Assertion)
    (v : DateValue) (e : Env) (w : World S) (a : Calendars) : Option (Image S) := do
  let m := TemporalWith.bagWorld r (TemporalMerge.property x.edit.input) w
  if TemporalWith.fault p v x.edit.input then none else do
    let out ← (TemporalWith.merged p v x.edit.input).propose p.system p.kind
    let (j,t,b) ← TemporalWith.create r p out m a
    let f ← e.assign (.script strict) (key x.edit.name) (.object j)
    return (j,out,f,t,b)

theorem perform_image (ok : Pass (step strict r p original src x id v e j z f) w a t b) :
    perform strict r p x v e w a = some (j,z,f,t,b) := by
  obtain ⟨change,write,_,_,_,rfl⟩ := step_iff.mp ok
  obtain ⟨_,u,bag,_,invoke,_⟩ := change.invoke
  have equ := bag.made.2.2
  subst u
  have run : Pass (TemporalWith.change p v x.edit.input z skip) w a w a :=
    TemporalWith.change_iff.mpr ⟨change.updated,skip_iff.mpr ⟨rfl,rfl⟩⟩
  obtain ⟨no,built⟩ := TemporalWith.change_determined run
  rw [perform,no]
  change (do
    let out ← (TemporalWith.merged p v x.edit.input).propose p.system p.kind
    let (j,t,b) ← TemporalWith.create r p out
      (TemporalWith.bagWorld r (TemporalMerge.property x.edit.input) w) a
    let f ← e.assign (.script strict) (key x.edit.name) (.object j)
    return (j,out,f,t,b)) = _
  exact Assign.bind_some_iff.mpr ⟨_,built,Assign.bind_some_iff.mpr
    ⟨(j,t,_),Assign.bind_some_iff.mpr ⟨_,invoke,rfl⟩,Assign.bind_some_iff.mpr
      ⟨_,write.assign,rfl⟩⟩⟩

def journey (strict : Bool) (r : TemporalMerge.Realm) (p : Params) :
    List Assertion → ObjectId → DateValue → Env → World S → Calendars → Option (Image S)
  | [],id,v,e,w,a => some (id,v,e,w,a)
  | x::xs,_,v,e,w,a => do
    let (j,z,f,t,b) ← perform strict r p x v e w a
    journey strict r p xs j z f t b

theorem journey_image (ok : Pass (segment strict r p original src xs id v e j z f) w a t b) :
    journey strict r p xs id v e w a = some (j,z,f,t,b) := by
  induction xs generalizing id v e w a with
  | nil =>
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := check_iff.mp ok
    rfl
  | cons x xs ih =>
    obtain ⟨k,one⟩ := choose_iff.mp ok
    obtain ⟨y,one⟩ := choose_iff.mp one
    obtain ⟨g,one⟩ := choose_iff.mp one
    obtain ⟨m,l,call,tail⟩ := seq_iff.mp one
    exact Assign.bind_some_iff.mpr ⟨_,perform_image call,ih tail⟩

theorem steps_image (ok : Pass (steps strict r p original src xs id v e f) w a t b) :
    ∃ j z, journey strict r p xs id v e w a = some (j,z,f,t,b) := by
  obtain ⟨j,first⟩ := choose_iff.mp ok
  obtain ⟨z,last⟩ := choose_iff.mp first
  exact ⟨j,z,journey_image last⟩

end JsProof.Test262.TemporalChainComposition
