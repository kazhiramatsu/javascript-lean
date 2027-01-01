import FlowTemporalWrongCall
import FlowTemporalWalkValues

/-!
An enabled inner loop allocates two new options objects and the array
containing them. All three elements, including the omitted option,
produce distinct caught errors. Disabled loops leave the world intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalWorld (allocate allocate_iff)
open TemporalTypesComposition (array array_iff)
open TemporalFutureComposition (Growth push exception add unchanged walk_growth array_growth)

def buildOptions (r : Realm) : Code S (List V × ObjectId) :=
  (allocate (optionObject r (ascii "constrain"))).bind fun left =>
    (allocate (optionObject r (ascii "reject"))).bind fun right =>
      let values := optionValues left right
      (array r values).bind fun i => .done (values,i)

theorem options_iff :
    Runs sys (buildOptions r) w (vs,i) t ↔ BuiltOptions r w vs i t := by
  rw [buildOptions,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,a,after⟩
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp a
    obtain ⟨_,_,b,rest⟩ := Runs.bind_iff.mp after
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp b
    obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨rfl,array_iff.mp made⟩
  · rintro ⟨rfl,made⟩
    exact ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,allocate_iff.mpr ⟨rfl,rfl⟩,Runs.bind_iff.mpr ⟨_,_,array_iff.mpr made,.done⟩⟩⟩

theorem built_count (ok : BuiltOptions r w vs i t) : vs.length = 3 ∧ Growth w t 3 0 := by
  obtain ⟨rfl,made⟩ := ok
  exact ⟨rfl,add (add (push _ _ _) (push _ _ _)) (array_growth made)⟩

theorem option_growth (ok : WithOption strict r e p fn dynamic v opt w t) :
    Growth w t 1 0 := exception ok.2.2.2.2

def optional (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program)
    (fn : ObjectId) (dynamic enabled : Bool) (v : V) : Code S Unit :=
  if enabled then (buildOptions r).bind fun (values,i) =>
    TemporalWalk.walk (optionCall strict r e p fn dynamic v) i values.length 0 values
  else .done ()

theorem optional_iff :
    Runs sys (optional strict r e p fn dynamic enabled v) w () t ↔
      OptionalLoop strict r e p fn dynamic enabled v w t := by
  rw [optional,OptionalLoop]
  split
  · rw [Runs.bind_iff]
    constructor
    · rintro ⟨⟨vs,i⟩,u,made,run⟩
      refine ⟨vs,i,u,options_iff.mp made,?_⟩
      exact (TemporalWalk.walk_iff (fun _ => option_iff)
        (fun ok => (option_growth ok).extendsHeap) (World.unchanged u)).mp run
    · rintro ⟨vs,i,u,made,all⟩
      exact ⟨(vs,i),u,options_iff.mpr made,(TemporalWalk.walk_iff (fun _ => option_iff)
        (fun ok => (option_growth ok).extendsHeap) (World.unchanged u)).mpr all⟩
  · exact ⟨(fun h => by cases h; rfl),fun eq => by cases eq; exact .done⟩

theorem optional_growth (ok : OptionalLoop strict r e p fn dynamic enabled v w t) :
    Growth w t (if enabled then 6 else 0) 0 := by
  unfold OptionalLoop at ok
  split at ok
  next active =>
    obtain ⟨vs,i,u,made,all⟩ := ok
    obtain ⟨len,allocated⟩ := built_count made
    have steps := walk_growth (fun step => option_growth step) all
    rw [len] at steps
    rw [ite_eq_left active]
    exact add allocated steps
  next off => subst t; rw [ite_eq_right off]; exact unchanged _

end JsProof.Test262.TemporalWrongComposition
