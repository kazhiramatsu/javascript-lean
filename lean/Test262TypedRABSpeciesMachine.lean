import Test262TypedRABSliceSpecies

/-!
The first constructor runs with the resize switch off. While slice
executes, the subclass forwards the original arguments to super, then
resizes the input. The generated receiver and the empty helper subclass
each add one real link to the constructor prototype chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed Witness SetRead)
open TypedArrays.Window (Prepared Request Span FreshCopy Refreshed Invoked)
open TypedArrays.Transfer (lane)
open DataViews (Bytes zeros pack pack_congr)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Region Image Buffer extent)
open IteratorResizeCallback (cells normalize emitted)
open TypedRABWindow (Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpecies (resultId outputBuffer)
open TypedRABCallback (source)
open TypedRABSlice (output)

open TypedArrays.Species (Produced)
open TypedRABSlice (current)
open TypedSpecies (selection)

def family (derived : Bool) : TypedSpecies.Memory :=
  if derived then
    ((TypedRABCallback.home true).setNode 16 {prototype:=some 8}).setNode 8 {prototype:=some 14}
  else TypedRABCallback.home true

def selected (d : Bool) := (TypedSpecies.call 15 (.object 2) [] (family d)).2

theorem choice (d : Bool) :
    SpeciesConstructor.Selected selection (family d) 0 (.normal 2,selected d) ∧
    (selected d).extra.calls = [⟨15,.object 2,[]⟩] := by
  cases d <;> exact ⟨SpeciesConstructor.run_iff.mp rfl,rfl⟩

def marked (h : TypedSpecies.Memory) :=
  {h with extra:={h.extra with made:=.resized}}

def superCall (e : Element) (n old : Nat) := (TypedRABSlice.factory e n old).construct

def factory (e : Element) (n old latest : Nat) :
    TypedArrays.Species.Ops TypedSpecies.State :=
  {TypedRABSlice.factory e n old with
    construct := fun ctor args h => Outcome.after (superCall e n old ctor args h)
      fun value t => some (.normal value,marked t)
    load := fun h i => .live (if i = 0 then
      (match h.extra.made with | .resized => latest | _ => old) else n*e.bytes)}

def completed (d : Bool) := marked (selected d)

theorem super (e : Element) (n old : Nat) (d : Bool) :
    superCall e n old 2 (.size n) (selected d) =
      some (.normal (.object resultId),selected d) := by
  change (if 2 = 2 ∧ TypedArrays.Species.Arguments.size n = .size n then _ else _) = _
  rw [ite_eq_left ⟨rfl,rfl⟩];rfl

theorem created (r : Region) (e : Element) (b t : Block) (n : Nat) (d : Bool) :
    Produced (factory e n b.size t.size) (current r e b) (.size n) (family d)
      (.normal (fresh e n),completed d) := by
  refine .normal (choice d).1 (.normal (a:=.object resultId) (t:=completed d) ?_ ?_)
  · rw [factory]
    dsimp only
    rw [super]
    rfl
  · refine Prod.ext (TypedArrays.Species.validated.mpr
      ⟨?_,⟨⟨n,fresh_length e n,Nat.le_refl _⟩,rfl⟩⟩) rfl
    let f : TypedArrays.Fixed := ⟨resultId,outputBuffer,e,n⟩
    exact f.validated rfl rfl

def after (armed : Bool) (b : Block) (size : Nat) :=
  if armed then Resizable.resized 0 b size else b

structure Forwarded (r : Region) (e : Element) (b t : Block) (n bytes : Nat)
    (d : Bool) : Prop where
  init : after false b bytes = b
  species : SpeciesConstructor.Selected selection (family d) 0 (.normal 2,selected d)
  entered : (factory e n b.size t.size).load (selected d) 0 = .live b.size
  base : superCall e n b.size 2 (.size n) (selected d) =
      some (.normal (.object resultId),selected d)
  hook : Resize 0 b bytes true (true,t)
  post : after true b bytes = t
  returned : Produced (factory e n b.size t.size) (current r e b) (.size n)
    (family d) (.normal (fresh e n),completed d)
  loaded : (factory e n b.size t.size).load (completed d) 0 = .live t.size

theorem forwarded {b t : Block} {size : Nat} (r : Region) (e : Element) (n : Nat)
    (d : Bool) (run : Resize 0 b size true (true,t)) :
    Forwarded r e b t n size d := by
  refine ⟨rfl,(choice d).1,?_,super e n b.size d,run,?_,created r e b t n d,
    rfl⟩
  · cases d <;> rfl
  · cases run;rfl
end JsProof.Test262.TypedRABSpecies
