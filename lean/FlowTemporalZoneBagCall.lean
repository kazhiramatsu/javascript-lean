import FlowTemporalZoneBagDispatch
import FlowTemporalZoneBagFinish
import FlowTemporalZoneBagRead

/-!
Implement resolve, create argument, enter member, optional first
copy, ordered field conversion and finish as one composable action.
The terminal peer and invalid-year cutoff are consequences of its
trace, rather than assumptions supplied to the action.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBagComposition
open Objects Objects.Temporal TemporalZoneBag
open Values (Number Text)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label Verdict)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound Output record)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
open TemporalWorld (Machine ensure ensure_iff)
open Flow (Runs)
variable {S A T : Type} {sys : Machine S} {w u t h : World S} {r : Realm} {strict : Bool}
  {zs zt zu : Zones} {global : Object} {k : TemporalZoneBag.Kind} {x : Text} {z : Zone} {d : Civil}
  {i j l : ObjectId} {a : Item} {b : Option Point} {p : Point} {n : Int}
  {g : Block} {q : Group} {prog : TemporalZoneBag.Program} {choice : Verdict}
  {goal : TemporalZoneBag.Goal} {enabled rev : Bool} {dur : Duration}
open TemporalTransferComposition (binding binding_iff reads)


structure Called (strict : Bool) (r : Realm) (k : TemporalZoneBag.Kind) (b : Option Point)
    (i : ObjectId) (x : Text) (a : Item) (w t : World S) : Prop where
  resolved : Resolved strict r k b i w
  arguments : ∃ j u v choice, TemporalTypes.Made r w (a.civil.bag x) j u ∧
    Brand k i j u ∧ Copy r b i (first k a) u v ∧ Convert v j a.civil x choice ∧
    Finished strict r k b i a x choice v t

def invoke (strict : Bool) (global : Object) (r : Realm) (k : TemporalZoneBag.Kind)
    (b : Option Point) (i : ObjectId) (x : Text) (a : Item) : Plan S :=
  seq (lift (resolve strict global r k b i)) <|
  (lift (TemporalFields.build r (a.civil.bag x))).bind fun j =>
    seq (lift (brand k i j)) <|
    seq (copy r b i (first k a)) <|
    (lift (convert j a.civil x)).bind (finish strict global r k b i a x)

theorem invoke_iff : Models (S:=S) (invoke strict global r k b i x a) (Called strict r k b i x a) where
  sound := by
    intro w zs t zt run
    rw [invoke,lifted_step resolve_iff,bind_iff] at run
    obtain ⟨entry,j,u,zu,allocation,rest⟩ := run
    obtain ⟨made,rfl⟩ := lift_iff.mp allocation
    have literal := TemporalFields.build_iff.mp made
    rw [lifted_step brand_iff,seq_iff] at rest
    obtain ⟨tag,v,zv,cp,next⟩ := rest
    obtain ⟨copied,keep⟩ := copy_iff.sound cp
    obtain ⟨choice,_,_,read,endStep⟩ := bind_iff.mp next
    obtain ⟨access,rfl⟩ := lift_iff.mp read
    obtain ⟨cv,rfl⟩ := convert_iff.mp access
    obtain ⟨result,last⟩ := finish_iff.sound endStep
    exact ⟨⟨entry,j,u,v,choice,literal,tag,copied,cv,result⟩,
      chain (unchangedLabels (TemporalFields.retained literal).1 _) (chain keep last)⟩
  complete := by
    rintro w zs t ⟨entry,j,u,v,choice,literal,tag,copied,cv,result⟩
    obtain ⟨zv,cp⟩ := copy_iff.complete (zs:=zs) copied
    obtain ⟨zt,last⟩ := (finish_iff (global:=global)).complete (zs:=zv) result
    refine ⟨zt,?_⟩
    rw [invoke,lifted_step resolve_iff,bind_iff]
    refine ⟨entry,j,u,zs,lift_iff.mpr ⟨TemporalFields.build_iff.mpr literal,rfl⟩,?_⟩
    rw [lifted_step brand_iff,seq_iff]
    exact ⟨tag,v,zv,cp,bind_iff.mpr
      ⟨choice,v,zv,lift_iff.mpr ⟨convert_iff.mpr ⟨cv,rfl⟩,rfl⟩,last⟩⟩

theorem called (given : Called strict r k b i x a w t) : Call strict r k b i x a w t := by
  obtain ⟨_,run⟩ := (invoke_iff (global:={})).complete (zs:=fun _ => none) given
  have ext := (invoke_iff.sound run).2.heap
  obtain ⟨entry,j,u,v,choice,literal,tag,copied,cv,result⟩ := given
  refine ⟨entry.listed,entry.lookup,entry.called,entry.method,
    ⟨j,u,v,choice,literal,tag,copied,cv,?_,finished result⟩,entry.source.later ext⟩
  intro why eq
  cases eq
  exact (stops cv).1

end JsProof.Test262.TemporalZoneBagComposition
