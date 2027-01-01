import FlowTemporalWrapScope

/-!
Symbolic declarations admit a concrete evaluation without an
environment or heap witness. The function uses only the next operation
and the previously reached state. It is shared by outer and local scopes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalMove (Statement Scope)
open TemporalDistanceComposition (plain plain_exact Image bindings bindings_iff)
open TemporalDay (Extension)
open TemporalMatrixComposition (setup)
variable {ds : List Statement} {st last : Store}

theorem projected :
    TemporalDistance.outer (ds.map TemporalDistance.Action.plain) = ds := by
  induction ds with
  | nil => rfl
  | cons _ _ tail => exact congrArg (List.cons _) tail

def concrete (r : Host) (c : Context) :
    Store → Env → World S → Calendars → List Statement → Option (Image S)
  | _,e,w,a,[] => some (e,w,a)
  | st,e,w,a,s::ds => do
    let mid ← TemporalMove.update c st s
    let (g,u,l) ← plain r c st e w a s
    concrete r c mid g u l ds

theorem concrete_exact (strict : Bool) (ok : ds.all TemporalMatrix.allowed)
    (ready : TemporalMove.State r.prior c st e w a) (scope : Scope st e ds)
    (trace : TemporalMove.run c st ds = some last) :
    ∃ f t b, concrete r c st e w a ds = some (f,t,b) ∧ Pass (setup strict r c e ds f) w a t b ∧
      Extension w a t b ∧ TemporalMove.State r.prior c last f t b := by
  induction ds generalizing st e w a with
  | nil =>
    cases trace
    exact ⟨e,w,a,rfl,check_iff.mpr ⟨rfl,rfl,rfl⟩,
      TemporalDay.same (World.unchanged _) _,ready⟩
  | cons s ds ih =>
    rw [TemporalMove.run] at trace
    obtain ⟨mid,one,tail⟩ := Shift.unpack trace
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    have scope' : Scope st e (s :: TemporalDistance.outer (ds.map TemporalDistance.Action.plain)) :=
      by rw [projected]; exact scope
    obtain ⟨g,u,l,image,ran,ex,more,post⟩ := plain_exact strict first ready scope' one
    rw [projected] at more
    obtain ⟨f,t,b,result,steps,keep,final⟩ := ih rest post more tail
    refine ⟨f,t,b,?_,choose_iff.mpr ⟨g,seq_iff.mpr ⟨u,l,ran,steps⟩⟩,ex.trans keep,final⟩
    rw [concrete]
    exact Assign.bind_some_iff.mpr ⟨_,one,Assign.bind_some_iff.mpr ⟨_,image,result⟩⟩

def scopeImage (strict : Bool) (r : Host) (c : Context) (st : Store) (e : Env)
    (w : World S) (a : Calendars) (ds : List Statement) : Option (Image S) := do
  let g ← bindings strict .constant e (TemporalMove.names ds)
  concrete r c st g w a ds

end JsProof.Test262.TemporalWrapComposition
