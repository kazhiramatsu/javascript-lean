import ObjectEnumerateProxy
import ObjectEnumerateOrdinary

/-!
Specialization to key-only methods on a proxy without a descriptor trap.
The forwarded lookup reports the current own descriptor of its target.
A successful key check can only complete normally or exceed a modeled
allocation bound. It cannot introduce a later TypeError.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate

variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId}
  {o : Object} {api : Method} {xs : List Key}

def Forwards (ops : Ops S) (h : Heap S) (i : ObjectId) (o : Object) : Prop :=
  ∀ k, ops.base.own h i k = some (.normal (o.own k),h)

def keyOnly : Method → Bool
  | .names | .symbols | .reflect | .enumerable .keys => true
  | _ => false

def projection (o : Object) (xs : List Key) : Method → List Value
  | .names => xs.filterMap onlyNames
  | .symbols => xs.filterMap onlySymbols
  | .reflect => xs.map nameValue
  | .enumerable _ => xs.filterMap (visible o)

def reports (o : Object) (i : ObjectId) (xs : List Key) : Method → List Event
  | .enumerable _ => queries o i xs
  | _ => []

theorem walk_forwarded (forward : Forwards ops h i o) (ks : List Key) (rev : List Value) :
    runPhase ops h (walk .keys i ks rev) =
    (runPhase ops h
      (.finish (rev.reverse ++ ks.filterMap (visible o)))).map (Trace.prepend (queries o i ks)) := by
  induction ks generalizing rev with
  | nil =>
    rw [List.filterMap_nil,List.append_nil,walk,queries]
    cases runPhase ops h (.finish rev.reverse) with
    | none => rfl
    | some trace => cases trace; rfl
  | cons k ks ih =>
    cases k with
    | symbol id =>
      rw [skip_symbol,queries,List.filterMap_cons,visible]
      exact ih rev
    | string name =>
      have query := forward (.string name)
      cases showKey : (o.own (.string name)).any Descriptor.enumerable with
      | false =>
        rw [skip_hidden query showKey,ih,front,queries,List.filterMap_cons,visible,showKey]
        rfl
      | true =>
        rw [key_visible query showKey,ih,front,queries,List.filterMap_cons,visible,showKey,
          List.reverse_cons,List.append_assoc]
        rfl


theorem projected (onlyKeys : keyOnly api = true) (forward : Forwards ops h i o) :
    (runPhase ops h (fromKeys api i xs)).map (Trace.prepend [.effect (.keys i (.normal xs))]) =
      observed h ops.factory (projection o xs api)
        (.effect (.keys i (.normal xs))::reports o i xs api) := by
  cases api with
  | names | symbols | reflect => exact packed _ _ _ _
  | enumerable kind =>
    cases kind with
    | values | entries => cases onlyKeys
    | keys =>
      rw [fromKeys,walk_forwarded forward,front,packed]
      rfl

theorem projected_normal {out : Trace S}
    (onlyKeys : keyOnly api = true) (forward : Forwards ops h i o)
    (ran : (runPhase ops h (fromKeys api i xs)).map
      (Trace.prepend [.effect (.keys i (.normal xs))]) = some out) :
    ∃ j, out.result = .normal j ∧ Created ops.factory h (projection o xs api) j out.heap ∧
      out.events = .effect (.keys i (.normal xs))::
        (reports o i xs api ++ [.array (projection o xs api) j]) := by
  rw [projected onlyKeys forward,observed] at ran
  cases allocation : create ops.factory h (projection o xs api) with
  | none => rw [allocation] at ran; cases ran
  | some result =>
    obtain ⟨index,post⟩ := result
    rw [allocation] at ran
    cases ran
    exact ⟨index,rfl,created allocation,rfl⟩

end JsProof.Objects.Enumerate
