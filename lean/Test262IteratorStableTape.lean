import Test262IteratorStableWrites

/-!
Run observation statements against one evolving shared block. A local
checker has to imply a concrete observation for every element kind,
every endianness, and every store consistent with the current image.
No write or resize step can reset another view to its initial state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)


variable {δ α : Type}

structure Engine (α : Type) where
  test : Buffer → α → Bool
  real : Element → Bool → Buffer → Block → α → Prop
  sound : ∀ {e le s b a}, Image e le s b → test s a = true → real e le s b a

def Action.allowed (test : Buffer → α → Bool) (s : Buffer) : Action α → Bool
  | .mutate m => m.valid s
  | .observe q => test s q

def Action.next (s : Buffer) : Action α → Buffer
  | .mutate m => m.apply s
  | .observe _ => s

def check (test : Buffer → α → Bool) (s : Buffer) : List (Action α) → Bool
  | [] => true
  | a::xs => a.allowed test s && check test (a.next s) xs

inductive Steps (engine : Engine α) (e : Element) (le : Bool) :
    Buffer → Block → List (Action α) → Buffer → Block → Prop where
  | done : Steps engine e le s b [] s b
  | write : Changed e le s b m b' → Image e le (m.apply s) b' →
      Steps engine e le (m.apply s) b' rest t last →
      Steps engine e le s b (.mutate m :: rest) t last
  | observe : engine.real e le s b q → Steps engine e le s b rest t last →
      Steps engine e le s b (.observe q :: rest) t last

variable {engine : Engine α} {e : Element} {le : Bool} {s : Buffer} {b : Block}
  {xs : List (Action α)} {p : Module δ α}

theorem steps (image : Image e le s b) (ok : check engine.test s xs = true) :
    ∃ t last, Steps engine e le s b xs t last ∧ Image e le t last := by
  induction xs generalizing s b with
  | nil => exact ⟨s,b,.done,image⟩
  | cons a xs ih =>
    rw [check,Bool.and_eq_true] at ok
    cases a with
    | mutate m =>
      obtain ⟨b',action,saved⟩ := change (m:=m) image ok.1
      obtain ⟨t,last,rest,final⟩ := ih saved ok.2
      exact ⟨t,last,.write action saved rest,final⟩
    | observe q =>
      obtain ⟨t,last,rest,final⟩ := ih image ok.2
      exact ⟨t,last,.observe (engine.sound image ok.1) rest,final⟩

def Module.passes (p : Module δ α) (engine : Engine α) :=
  p.setup.valid && check engine.test (empty p.setup.initial) p.actions

def Performs (p : Module δ α) (engine : Engine α) (le : Bool) (e : Element) :=
  ∃ t last, Steps engine e le (empty p.setup.initial) (extent e p.setup.initial zeros)
    p.actions t last ∧ Image e le t last

structure Executed (p : Module δ α) (engine : Engine α) : Prop where
  setup : p.setup.Ready
  loop : ∀ le enabled, TypedArrayFamily.Visits (Performs p engine le)
    (ForOf.Resize.constructors enabled)

theorem executes (ok : p.passes engine = true) : Executed p engine := by
  rw [Module.passes,Bool.and_eq_true] at ok
  have ready := Setup.ready ok.1
  refine ⟨ready,fun le enabled => TypedArrayFamily.visits_iff.mpr ?_⟩
  intro e _
  exact steps (empty_image e le ready.size) ok.2
end JsProof.Test262.IteratorStable
