import FlowKeyedEffectsIterator

/-!
Connect membership and iterator plans to the general Set loop.
Count a terminal next when requested by the script, and call return
exactly once on a counting iterator when the loop exits early.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


def counting (vs : List Datum) : Plan (Option V) :=
  .read fun s =>
  match atSlot vs s.index with
  | none => .write s.next.finish (.done none)
  | some d => .write s.next (.done (some (.primitive d)))

theorem counting_eq (vs : List Datum) (s : Effects) :
    effect (counting vs) s = some (counted vs s) := by
  rw [counting,effect,counted];cases atSlot vs s.index <;> rfl

def pull (f : Feed) : Plan (Option V) :=
  .read fun s =>
  insist (s.opened && !s.closed && decide (s.index < 2^53-1)) <|
  match f with
  | .forbidden | .failingGenerator => .blocked "unsupported pull"
  | .generator ys => generator ys
  | .changing src => changing src
  | .tracing o => traced o
  | .counting vs => counting vs

theorem pull_eq (f : Feed) (s : Effects) :
    effect (pull f) s = KeyedEffects.pull f s := by
  unfold pull KeyedEffects.pull
  rw [effect,test]
  apply continue_eq;intro _
  cases f with
  | generator => exact generator_eq ..
  | changing => exact changing_eq ..
  | tracing => exact traced_eq ..
  | counting => exact counting_eq ..
  | _ => rfl

def close (f : Feed) : Plan Unit :=
  .read fun s =>
  insist (s.opened && !s.closed && decide (s.returns < 2^53-1)) <|
    match f with
    | .counting _ => .write {s.finish with returns := s.returns+1} (.done ())
    | _ => .write s.finish (.done ())

theorem close_eq (f : Feed) (s : Effects) :
    store (close f) s = KeyedEffects.close f s := by
  unfold close KeyedEffects.close
  rw [store_read,store_test]
  apply continue_eq;intro _
  cases f <;> rfl

def actions (arg : Protocol) : KeyedSet.Actions Effects :=
  ⟨Effects.live,testHas arg.has,openKeys arg,pull arg.feed,close arg.feed⟩

theorem hooks (arg : Protocol) : KeyedSet.Models (actions arg) (KeyedEffects.hooks arg) :=
  ⟨fun _ => rfl,has_eq arg.has,open_eq arg,pull_eq _,close_eq _⟩

theorem early {z : Effects} {op : Operation} {acc : Keyed.Table} {vs : List Datum}
    {q : Keyed.Combine.Point} (count : arg.feed = .counting vs)
    (step : Trace (KeyedSet.tick (actions arg) op (.pull acc)) s q z)
    (got : Trace (pull arg.feed) s (some v) t)
    (ended : Keyed.Combine.breaks op v t.live = true) :
    q = .done (.truth false) ∧ z.index = s.index+1 ∧ z.returns = s.returns+1 := by
  rw [Trace,trace_iff,pull_eq] at got
  exact close_counted count ((KeyedSet.tick_iff (hooks arg)).mp step) got ended

end JsProof.Test262.KeyedEffectsComposition
