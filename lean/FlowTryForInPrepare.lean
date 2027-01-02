import FlowTryLoopRun
import FlowForInWalk
import FlowLinearQuery
import Test262TryForInBody

/-!
Construct a fresh zero-length array, check assignability and perform
each indexed write in order. The initial enumeration certifies a
bounded walk on the immutable heap. It does not execute the loop body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryForInComposition
open Flow.Linear
open Values (Text)
open Objects.ForIn (still Cursor)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Atom Statement Represents build builds)
open TryForIn (Suite)
open ConcatScripts (Realm)
abbrev Setup := TryForIn.Context
variable {s t : Store} {ctx : Setup} {b : Suite} {r : TryFlow.Result Atom}
  {scope : Scope} {xs : ThrowArray.Triple}

def make (args : List Objects.Value) : Code Realm Nat :=
  fetch (Objects.Arrays.construct (some ArrayScripts.arrayProto) args) fun obj =>
    .read fun h =>
      let pair := ThrowArray.allocate h obj
      .write pair.2 (.done pair.1)

theorem make_eq (args h) : effect (make args) h = ThrowArray.make args h := by
  rw [make,Flow.Linear.lookup,ThrowArray.make];rfl

def put (i n : Nat) (x : Text) : Code Realm Unit :=
  let k := Objects.Assign.indexKey n
  .read fun h => fetch (Objects.search h i k h.nodes.length) fun found =>
    insist (SearchEffects.assignable found) <|
    fetch (SearchScripts.write (SearchEffects.project h) i k (ThrowArray.str x)) fun next =>
      .write (SearchEffects.merge h next) (.done ())

theorem put_eq (i n x h) :
    store (put i n x) h =
      SearchEffects.write h i (Objects.Assign.indexKey n) (ThrowArray.str x) := by
  rw [put,store_read,store_fetch,SearchEffects.write]
  apply continue_eq
  intro found
  rw [store_test]
  apply continue_eq
  intro _
  rw [store_fetch];rfl

def setup (xs : ThrowArray.Triple) : Code Realm Nat :=
  (make []).bind fun i =>
    (put i 0 xs.a).bind fun _ =>
    (put i 1 xs.b).bind fun _ =>
    (put i 2 xs.c).bind fun _ => .done i

theorem setup_eq (xs h) : effect (setup xs) h = ThrowArray.setup xs h := by
  rw [setup,sequence,make_eq,ThrowArray.setup]
  apply continue_eq
  rintro ⟨i,t⟩
  rw [resume,put_eq]; apply continue_eq
  intro first
  rw [resume,put_eq]; apply continue_eq
  intro second
  rw [resume,put_eq]; rfl

theorem setup_iff {h t : Realm} {i : Nat} :
    Trace (setup xs) h i t ↔ ThrowArray.Built xs h i t := by
  rw [Trace,trace_iff,setup_eq,ThrowArray.setup_iff]

def prepare (xs : ThrowArray.Triple) : Query.Op Setup :=
  (isolate ConcatScripts.initial (setup xs)).bind fun pair =>
    (isolate pair.2 (Flow.ForInLoop.walk (fun _ => .done ()) 64
      (Objects.ForIn.start pair.1))).bind fun full =>
       require (full.1 = TryForIn.indices) (.done ⟨pair.1,pair.2,full.1⟩)

theorem prepare_eq (xs) : Query.eval (prepare xs) = TryForIn.prepare xs := by
  rw [prepare,Query.bind,Query.run,setup_eq,TryForIn.prepare]
  apply continue_eq
  rintro ⟨i,h⟩
  rw [Query.bind,Query.run,Flow.ForInLoop.walk_effect
    (body := still) (fun _ _ => rfl)]
  apply continue_eq
  rintro ⟨keys,t⟩
  dsimp only
  unfold require guard
  by_cases same : keys = TryForIn.indices
  · rw [ite_eq_left same,ite_eq_left same];rfl
  · rw [ite_eq_right same,ite_eq_right same];rfl

def Ready (ctx : Setup) : Prop :=
  Objects.ForIn.run still 64 ctx.heap (Objects.ForIn.start ctx.array) = some (ctx.keys,ctx.heap)

theorem prepared (run : Trace (prepare xs) () ctx ()) :
    ThrowArray.Built xs ConcatScripts.initial ctx.array ctx.heap ∧ ctx.Valid ∧ Ready ctx := by
  rw [Trace,Query.trace,prepare_eq] at run
  obtain ⟨made,ok⟩ := TryForIn.prepared run
  refine ⟨made,ok,?_⟩
  obtain ⟨⟨i,h⟩,_,run⟩ := GeneratorMeta.unpack run
  obtain ⟨⟨keys,t⟩,walk,run⟩ := GeneratorMeta.unpack run
  obtain ⟨_,_,last⟩ := GeneratorMeta.unpack run
  cases last
  cases (Objects.ForIn.sound walk).unchanged
  exact walk

end JsProof.Test262.TryForInComposition
