import Test262TemporalNowObservations
import ObjectExoticPrimitive

/-!
String(Temporal.Now) first performs ToPrimitive with the string hint.
Rule out an exotic converter by lookup. Dispatch the inherited method
with the namespace as receiver and run the standard tag algorithm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

namespace Display

variable {S : Type} {h : Heap S} {root i f : ObjectId} {calls : IntrinsicType.Callability}
  {ids : TemporalBuiltin.Parents}

structure Ready (h : Heap S) (calls : IntrinsicType.Callability) (ids : TemporalBuiltin.Parents)
    (root i f : ObjectId) : Prop where
  live : TemporalBuiltin.Live h calls ids root i .now
  absent : ∀ call, Get call h i (.symbol 1) (.object i) 2 (.normal .undef,h)
  method : ∀ call, Get call h i Conversion.toStringKey (.object i) 2 (.normal (.object f),h)
  valid : calls f = true

def ops (calls : IntrinsicType.Callability) (f : ObjectId) (r : Boxing.Realm S)
    (call : Calls S) : Conversion.Operations S where
  get h j k := Objects.get call h j k (.object j) 2
  callable _ v := match v with | .object j => calls j | _ => false
  call h v receiver args :=
    if v = .object f ∧ args = [] then
      Tagging.run (TemporalBuiltin.operations r call calls) h receiver
    else none

theorem string (yes : Ready h calls ids root i f) (r : Boxing.Realm S) (call : Calls S) :
    Conversion.Exotic.run (ops calls f r call) 1 h (some .string) (.object i) =
      some (.normal TemporalBuiltin.Target.now.display,h) := by
  have absent : (ops calls f r call).get h i (.symbol 1) = some (.normal .undef,h) :=
    get_iff.mp (yes.absent call)
  have method : (ops calls f r call).get h i Conversion.Hint.string.first =
      some (.normal (.object f),h) := get_iff.mp (yes.method call)
  have dispatch : (ops calls f r call).call h (.object f) (.object i) [] =
      some (.normal TemporalBuiltin.Target.now.display,h) := by
    dsimp only [ops]
    rw [ite_eq_left (And.intro rfl rfl)]
    exact TemporalBuiltin.display_run yes.live r call
  apply Conversion.Exotic.run_iff.mpr
  apply Conversion.Exotic.FromObject.fallback absent rfl
  apply Conversion.Ordinary.immediate
  exact Conversion.Attempts.called method yes.valid dispatch

open TemporalBuiltin.Example
def base : Object := ({ } : Object).put Conversion.toStringKey (.data (.object 5) true false true)
def exampleHeap : Heap Unit :=
  ⟨[subject .now,base,{prototype := some 1},{prototype := some 1},box "Now" 0,
    {prototype := some 2}],()⟩

theorem ready : Ready exampleHeap (TemporalBuiltin.Example.calls .now) parents 4 0 5 := by
  refine ⟨⟨.now ⟨_,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    by decide,rfl,_,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,rfl⟩
  · intro call; exact get_iff.mpr rfl
  · intro call; exact get_iff.mpr rfl

end Display


end JsProof.Test262.TemporalNow
