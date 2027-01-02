import FlowKeyedConstructorEvents

/-!
Reserve the checker’s 24 steps for each test and allow extra budget
for correspondence with an arbitrary finite derivation. Test one command
against the full history, heap, symbol registry and count of its prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstructorComposition
open Values Objects Flow.Linear KeyedConstructor
open GeneratorMeta (V key repack unpack)
open KeyedTable (Brand Leaf)
open Keyed.Constructor (Context End)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedConstructor.State} {h u : World} {x : Exercise}
  {out : End Registers} {fuel : Nat} {cmd : Cmd} {scope : KeyedConstructor.Scope}
  {xs ys : List Cmd} {p : KeyedConstructor.Program} {strict helpers : Bool}


def exercise (fuel : Nat) (x : Exercise) : Plan Unit :=
  .read fun s =>
  fetch s.scope fun scope =>
  ask (input s x.arg) fun h =>
    KeyedConstruction.launch (request x scope h) (24+fuel) fun _ => record x

theorem exercise_eq (x : Exercise) (s : KeyedConstructor.State) :
    store (exercise 0 x) s = KeyedConstructor.test s x := by
  rw [exercise,store_read,KeyedConstructor.test]
  apply store_lookup;intro scope
  rw [KeyedConstruction.ask_store,input_eq]
  apply continue_eq;intro h
  rw [KeyedConstruction.launch_eq _ [.object scope.source.id]]
  dsimp only [request]
  apply continue_eq;rintro ⟨id,w⟩
  apply continue_eq;intro out;exact record_eq ..

theorem exercise_iff :
    Trace (exercise fuel x) s () t ↔ ∃ scope h,
      s.scope = some scope ∧ initial s x.arg = some h ∧
      Trace (KeyedConstruction.launch (request x scope h) (24+fuel) (fun _ => record x)) s () t := by
  rw [Trace,store_trace,exercise,store_read,store_fetch]
  constructor
  · intro ok
    obtain ⟨scope,found,ok⟩ := unpack ok
    rw [KeyedConstruction.ask_store,input_eq] at ok
    obtain ⟨h,got,last⟩ := unpack ok
    exact ⟨_,_,found,got,store_trace.mpr last⟩
  · rintro ⟨_,_,found,got,last⟩
    refine repack found ?_
    rw [KeyedConstruction.ask_store,input_eq]
    exact repack got (store_trace.mp last)

theorem exercise_sound (ok : Trace (exercise fuel x) s () t) : Tested s x t := by
  obtain ⟨scope,h,found,got,last⟩ := exercise_iff.mp ok
  obtain ⟨_,_,_,made,ran,seen⟩ := KeyedConstruction.launch_sound last
  exact ⟨_,_,_,_,_,found,got,made,ran,observed.mp seen⟩

theorem exercise_complete (ok : Tested s x t) :
    Enough fun fuel => Trace (exercise fuel x) s () t := by
  obtain ⟨scope,h,i,u,out,found,got,made,ran,seen⟩ := ok
  have stage := KeyedConstruction.launch_complete (r := request x scope h)
    (next := fun _ => record x) made ran (observed.mpr seen) 24
  exact stage.map fun _ last => exercise_iff.mpr ⟨_,_,found,got,last⟩

theorem tested : (∃ n, Trace (exercise n x) s () t) ↔ Tested s x t :=
  ⟨fun ⟨_,ok⟩ => exercise_sound ok,fun ok => (exercise_complete ok).once⟩

theorem history (ok : Trace (exercise fuel x) s () t) :
    ∃ obs, t.history = obs::s.history ∧ obs.exception = x.expected ∧ obs.count = t.count :=
  (exercise_sound ok).history

end JsProof.Test262.KeyedConstructorComposition
