import Test262TypedOwnInfinityConstruct
import ObjectCompoundEnv
import Test262TypedArrayIndexSearch

/-!
With-environment lookup, ECMA-262 §§9.1.1.2.1 and 10.4.5.3.
All three queries miss on the detached view. The first query is
canonical even though its Number value is not a finite integer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnInfinity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified)
open TypedArraySetup (Request Built Detached)
open TypedArrayStates (Layout)
open KeyedTable.Read (take word Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish increment nat)
open TypedGetter (Small)

open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedStaticGate.Id (arrayProto src record valueOf)
open TypedInput (request)
open TypedInputCells (State Memory Event Place Stored compatible ops base emit
  unsupported member stored)
open TypedInputHooks (Shape sample literal)

open JsProof.Objects.Compound
open Assignments (ascii)

def global : Object :=
  {properties:=[(key "assert",.fresh (.object 3)),
    (key "Infinity",.data (.primitive (.number .posInfinity)) false false false)]}

def projection (v : Nat) : Heap Nat := ⟨[{prototype:=some 1},{},global,{},{}],v⟩

def context (x : String) : Env.Context Nat where
  name := ascii x
  strict := false
  unscopables := Symbols.Constant.unscopables.id
  calls := fun _ _ _ h => (.typeError,h)
  load := fun h i => if i = 0 ∧ x = "counter" then some (num h.extra) else none
  store := fun _ _ _ => none
  referenceError := fun h => (.undef,h)

def fallback (x : String) := if x = "counter" then Env.Record.frame 0 else .object 2 false

def scope : List Env.Record := [.object 0 true,.frame 0,.object 2 false]

def failed (e : Element) : Witness :=
  ⟨0,⟨e,4,0,some 1⟩,.detached⟩

theorem infinity {S : Type} (a : Snapshot) (off : a.record.capacity = .detached)
    (h : Heap S) (fuel : Nat) :
    TypedArrayIndex.has a h (key "Infinity") fuel = some false := by
  have tag : Classified (key "Infinity") (.numeric .posInfinity) :=
    TypedArrayIndex.classified_iff.mp rfl
  exact (TypedArrayIndex.detached_absent (a:=a) tag off h fuel).2.1

structure Outer (e : Element) (v : Nat) (x : String) (answer : V) : Prop where
  exotic : ∀ le data, TypedArrayIndex.has ⟨failed e,le,data⟩ (projection v) (key x)
    (projection v).nodes.length = some false
  noMask : Env.has (context x) (projection v) (.object 0 true) =
    some (.normal false,projection v)
  owner : Env.Resolves (context x) (projection v) scope
    (.normal (some (fallback x)),projection v)
  value : Env.read (context x) (projection v) (some (fallback x)) =
    some (.normal (fallback x,answer),projection v)

theorem outer (e : Element) (v : Nat) :
    Outer e v "Infinity" (.primitive (.number .posInfinity)) ∧
    Outer e v "assert" (.object 3) ∧ Outer e v "counter" (num v) := by
  refine ⟨⟨fun le data => infinity _ rfl _ _,rfl,Env.resolve_iff.mp rfl,rfl⟩,
    ⟨?_,rfl,Env.resolve_iff.mp rfl,rfl⟩,⟨?_,rfl,Env.resolve_iff.mp rfl,rfl⟩⟩
  all_goals
    exact fun _ _ => TypedArrayIndex.has_iff.mpr
      ⟨none,.ordinary (TypedArrayIndex.classified_iff.mp rfl) (search_iff.mpr rfl),rfl⟩

-- The constructor, branded getter and lexical projection keep separate
-- address spaces. Project the same two distinct identities, element,
-- fixed count and offset. Detach only changes the buffer capacity.
structure DetachedScope (e : Element) (v : Nat) : Prop where
  distinct : location.target ≠ location.block
  layout : (location.view e).view = ⟨e,location.block,0,some 1⟩
  before : (location.view e).capacity = .live (1*e.bytes)
  buffer : TypedGetter.Returned ⟨e,0,some 1⟩ (.live (1*e.bytes)) .buffer
    (.object TypedArrayStates.bufferId)
  detach : Detached ⟨e,0,some 1⟩ (1*e.bytes)
  after : (failed e).capacity = .detached
  outside : Outer e v "Infinity" (.primitive (.number .posInfinity))
  harness : Outer e v "assert" (.object 3)
  query : Outer e v "counter" (num v)

theorem moved (e : Element) (v : Nat) : DetachedScope e v := by
  obtain ⟨a,b,c⟩ := outer e v
  exact ⟨Nat.ne_of_lt (Nat.lt_add_of_pos_right (show 0 < 3 by decide)),rfl,rfl,
    (TypedGetter.direct (n:=1) (by unfold Small;decide) e .buffer).2,
    TypedArraySetup.detach _ _,rfl,a,b,c⟩
end JsProof.Test262.TypedOwnInfinity
