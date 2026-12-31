import Test262SmTypedFill
import ObjectTypedWith

/-!
Value conversion through an ordinary number-hint hook throwing a fresh instance of a local empty base class. Carry the exact thrown object across the conversion and retain each allocation for later iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReplace
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)


-- A projection disjoint from the typed array method table. Identities for
-- the class and its prototype, the literal and its method are 35 through 38.
def ctor := (GeneratorMeta.fn 27 "Err" 0).put (key "prototype") (.data (.object 36) false false false)
def proto := ({prototype:=some 0} : Object).put (key "constructor") (.data (.object 35) true false true)
def box := ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 38))
def argument := Value.object 37
def cell : Object := {prototype:=some 36}
def seed : World :=
  ((((HarnessSelf.initial.allocate ctor).2.allocate proto).2.allocate box).2.allocate
    (GeneratorMeta.fn 27 "valueOf" 0)).2

-- Only append fresh exception objects during this traversal.
def extended (xs : List Object) : World := {seed with nodes:=seed.nodes ++ xs}
def Stable (h : World) := Ready h ∧ ∃ xs, h = extended xs
def added (h : World) := (h.allocate cell).2

theorem seeded : Stable seed := by
  refine ⟨fun _ _ hit => ?_,[],rfl⟩
  exact Heap.allocate_preserves (Heap.allocate_preserves
    (Heap.allocate_preserves (Heap.allocate_preserves hit _) _) _) _

theorem Stable.after {h} (ok : Stable h) : Stable (added h) := by
  obtain ⟨ready,xs,rfl⟩ := ok
  refine ⟨fun _ _ hit => Heap.allocate_preserves (ready _ _ hit) _,xs ++ [cell],?_⟩
  simp only [added,Heap.allocate,extended,List.append_assoc]

def entry := FunctionNew.Base.construct TryCatch.calls
  (fun _ t => some (.normal .undef,t)) 0 35 1

def raised (h : World) : Objects.Outcome TryCatch.State V :=
  (.throwValue (.object h.nodes.length),added h)

def dispatch (h : World) (method receiver : V) (args : List V) :
    Option (Objects.Outcome TryCatch.State V) := do
  guard (method = .object 38 ∧ receiver = argument ∧ args = [])
  let (.normal v,t) ← entry h | none
  pure (.throwValue v,t)

def methods : Conversion.Operations TryCatch.State :=
  ⟨fun h i k => Objects.get TryCatch.calls h i k (.object i) 2,
   fun _ m => decide (m = .object 38),dispatch⟩

def fallible (h : World) (x : V) : Option (Objects.Outcome TryCatch.State Datum) := do
  let out ← Conversion.Exotic.run methods 0 h (some .number) x
  out.bind fun v t => do
    let .primitive d := v | none
    pure (← TypedArrayWrite.scalar false d,t)

def failure (n : Nat) : Ops TryCatch.State :=
  ⟨fun _ => SmTypedHook.width n (.live (SmTypedHook.bytesOf n)),SmTypedHook.numeric,fallible⟩

structure Thrown (h t : World) : Prop where
  fresh : h.node h.nodes.length = none
  made : FunctionNew.Base.Constructed TryCatch.calls (fun _ u => some (.normal .undef,u))
    0 35 1 h (.normal (.object h.nodes.length),t)
  node : t.node h.nodes.length = some cell
  method : Get TryCatch.calls h 37 Conversion.valueOfKey argument 2 (.normal (.object 38),h)
  call : dispatch h (.object 38) argument [] = some (.throwValue (.object h.nodes.length),t)
  convert : Conversion.Exotic.FromObject methods 0 h 37 (some .number) (.throwValue (.object h.nodes.length),t)
  scalar : fallible h argument = some (.throwValue (.object h.nodes.length),t)
  exactHeap : t = added h

theorem thrown {h} (ok : Stable h) : Thrown h (added h) := by
  obtain ⟨_,xs,rfl⟩ := ok
  exact ⟨Heap.allocate_fresh _ cell,FunctionNew.Base.construct_iff.mp rfl,
    Heap.node_allocate _ cell,get_iff.mpr rfl,rfl,Conversion.Exotic.fromObject_iff.mp rfl,rfl,rfl⟩

def arrive : TryCatch.Action := fun h => some (.thrown (.object h.nodes.length),added h)

structure Caught (h t : World) : Prop where
  constructorRead : Get TryCatch.calls t h.nodes.length (key "constructor") (.object h.nodes.length) 2
    (.normal (.object 35),t)
  checked : TryFlow.Execution .undef arrive (some (SmCaught.catchError 35)) none h (.returned .undef,t)

theorem caught {h} (ok : Stable h) : Caught h (added h) := by
  have present : (added h).node 36 = some proto := by
    obtain ⟨_,xs,eq⟩ := ok.after
    rw [eq]
    rfl
  have found : Get TryCatch.calls (added h) h.nodes.length (key "constructor") (.object h.nodes.length) 2
      (.normal (.object 35),added h) :=
    ⟨some ⟨36,.data (.object 35) true false true⟩,.parent (h.node_allocate cell) rfl rfl
      (.own present rfl),.data⟩
  have success : SmCaught.catchError 35 (.object h.nodes.length) (added h) =
      some (.returned .undef,added h) := by
    simp only [SmCaught.catchError]
    rw [get_iff.mp found]
    rfl
  exact ⟨found,TryFlow.caught (x:=Objects.Value.object h.nodes.length) (t:=added h) rfl success⟩

end JsProof.Test262.SmTypedReplace
