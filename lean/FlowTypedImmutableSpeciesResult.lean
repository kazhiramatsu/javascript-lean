import FlowTypedImmutableSpeciesBuild
import FlowTypedImmutableSpeciesInput
import FlowTypedImmutableConvert

/-! Repeat the construction with identical input state for read
access. This controls for brand and size while write access fails.
Any later continuation is skipped on that failing branch. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableSpeciesFlow
open TypedImmutableSpecies (Event Method Memory point receiver plan answer filtered collected
  getter rangeOps query cut sliced Before requesting)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Immutable (World Access)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features Family)
variable {a : Snapshot} {e : Element} {op : Method} {w : World} {f : Factory}
  {h t : Memory} {u v : TypedImmutableSpecies.State} {n : Nat} {x y : Datum} {le : Bool}
  {xs ys : Column} {p : TypedImmutableSpecies.Program}
open TypedImmutableSpecies (installed symbol Failed)
open Objects.SpeciesConstructor (ctorKey)
open ImmutableTrial (ValuesOf values_iff Moved moved_iff)

structure FailedRun (op : Method) (a : Snapshot) (e : Element) (w : World) (n : Nat)
    (u v : TypedImmutableSpecies.State) : Prop where
  entered : Start a op u (requesting op)
  ordinary : Trace (fetch (TypedArrayIndex.route ctorKey) .done) () .ordinary ()
  first : installed ctorKey 4
  second : installed symbol 5
  run : Trace (execute a w e n op .write) (point u) .typeError (point v)
  size : v.request = some (requesting op)
  kept : v.kept = u.kept
  abort : ∀ next : Witness → Code Memory (Objects.Completion Objects.Value),
    Trace (Flow.ObjectEffect.next (execute a w e n op .write) next) (point u) .typeError (point v)

theorem failed_iff : FailedRun op a e w n u v ↔ Failed op a e w n u v := by
  have tag : Trace (fetch (TypedArrayIndex.route ctorKey) .done) () .ordinary () ↔
      TypedArrayIndex.Classified ctorKey .ordinary := by
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,TypedArrayIndex.classified_iff]
  exact ⟨fun ok =>
    ⟨start_iff.mp ok.entered,tag.mp ok.ordinary,ok.first,ok.second,execute_iff.mp ok.run,
      ok.size,ok.kept,Objects.TypedArrays.Immutable.Create.no_callback (execute_iff.mp ok.run)⟩,
    fun ok => ⟨start_iff.mpr ok.entered,tag.mpr ok.ordinary,ok.firstGetter,ok.secondGetter,
      execute_iff.mpr ok.result,ok.size,ok.retained,skipped (execute_iff.mpr ok.result)⟩⟩

def Trial (p : TypedImmutableSpecies.Program) (le : Bool) (f : Factory) (e : Element) :=
  ∃ xs ys a w u v, ValuesOf e p.input xs ∧ ValuesOf e p.output ys ∧
    Input e le xs f a ∧ Readable a f ∧ Moved e le ys w ∧
    FailedRun p.op a e w ys.length u v ∧ v.events.map Event.label = p.events ∧
    Trace (execute a w e ys.length p.op .read) (point u) (.normal (full e ys.length 1)) (point v)

theorem trial_iff : Trial p le f e ↔ TypedImmutableSpecies.Ran p le f e :=
  ⟨fun ⟨xs,ys,a,w,u,v,m,j,src,rd,dst,err,eq,other⟩ =>
    ⟨xs,ys,a,w,u,v,values_iff.mp m,values_iff.mp j,input_iff.mp src,readable_iff.mp rd,
      moved_iff.mp dst,failed_iff.mp err,eq,execute_iff.mp other⟩,
    fun ⟨xs,ys,a,w,u,v,m,j,src,rd,dst,err,eq,other⟩ =>
    ⟨xs,ys,a,w,u,v,values_iff.mpr m,values_iff.mpr j,input_iff.mpr src,readable_iff.mpr rd,
      moved_iff.mpr dst,failed_iff.mpr err,eq,execute_iff.mpr other⟩⟩

end JsProof.Test262.ImmutableSpeciesFlow
