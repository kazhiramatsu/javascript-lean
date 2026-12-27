import ObjectEnumerateOrder
import ObjectEnumerateResult

/-!
Specialize descriptor-only enumeration to ordinary objects. The trace
contains the own-key snapshot, one current descriptor query per string
for Object.keys, and the result allocation. No getter is run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Enumerate
open Values

variable {S : Type}

def ordinary (f : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S) : Ops S :=
  ⟨Assign.ordinary call box,f⟩

def visible (o : Object) : Key → Option Value
  | .symbol _ => none
  | .string name =>
    if (o.own (.string name)).any Descriptor.enumerable then some (.primitive (.text name))
    else none

def queries (o : Object) (i : ObjectId) : List Key → List Event
  | [] => []
  | .symbol _ :: rest => queries o i rest
  | .string name :: rest => .effect (.own i (.string name) (.normal (o.own (.string name)))) ::
      queries o i rest

variable {h t : Heap S} {f : Arrays.Factory S} {call : Calls S} {box : Assign.Boxing S}
  {i j : ObjectId} {o : Object}

theorem front (es : List Event) (x : Event) (r : Option (Trace S)) :
    (r.map (Trace.prepend es)).map (Trace.prepend [x]) = r.map (Trace.prepend (x::es)) := by
  cases r <;> rfl

theorem walk_keys (node : h.node i = some o) (ks : List Key) (rev : List Value) :
    runPhase (ordinary f call box) h (walk .keys i ks rev) =
    (runPhase (ordinary f call box) h
      (.finish (rev.reverse ++ ks.filterMap (visible o)))).map (Trace.prepend (queries o i ks)) := by
  induction ks generalizing rev with
  | nil =>
    rw [List.filterMap_nil,List.append_nil,walk,queries]
    cases runPhase (ordinary f call box) h (.finish rev.reverse) with
    | none => rfl
    | some trace => cases trace; rfl
  | cons k ks ih =>
    cases k with
    | symbol id =>
      rw [skip_symbol,queries,List.filterMap_cons,visible]
      exact ih rev
    | string name =>
      let ops := ordinary f call box
      have query : ops.base.own h i (.string name) =
          some (.normal (o.own (.string name)),h) :=
        Assign.ordinary_own node call box _
      cases showKey : (o.own (.string name)).any Descriptor.enumerable with
      | false =>
        rw [skip_hidden query showKey,ih,front,queries,List.filterMap_cons,visible,showKey]
        rfl
      | true =>
        rw [key_visible query showKey,ih,front,queries,List.filterMap_cons,visible,showKey,
          List.reverse_cons,List.append_assoc]
        rfl

def observed (h : Heap S) (f : Arrays.Factory S) (xs : List Value) (es : List Event) :
    Option (Trace S) :=
  (create f h xs).map fun (j,t) => ⟨.normal j,t,es ++ [.array xs j]⟩

theorem packed (ops : Ops S) (h : Heap S) (xs : List Value) (events : List Event) :
    (runPhase ops h (.finish xs)).map (Trace.prepend events) =
      observed h ops.factory xs events := by
  rw [observed,runPhase]
  cases create ops.factory h xs <;> rfl

theorem keys (node : h.node i = some o) :
    run (ordinary f call box) h (.enumerable .keys) (.object i) =
      observed h f (o.ownKeys.filterMap (visible o))
        (.effect (.keys i (.normal o.ownKeys))::queries o i o.ownKeys) := by
  rw [snapshot (ops := ordinary f call box) (Assign.ordinary_keys node call box),
    fromKeys,walk_keys node,front,packed]
  rfl

theorem names (node : h.node i = some o) :
    run (ordinary f call box) h .names (.object i) =
      observed h f (o.ownKeys.filterMap onlyNames) [.effect (.keys i (.normal o.ownKeys))] := by
  rw [snapshot (ops := ordinary f call box) (Assign.ordinary_keys node call box),fromKeys,packed]
  rfl

theorem symbols (node : h.node i = some o) :
    run (ordinary f call box) h .symbols (.object i) =
      observed h f (o.ownKeys.filterMap onlySymbols) [.effect (.keys i (.normal o.ownKeys))] := by
  rw [snapshot (ops := ordinary f call box) (Assign.ordinary_keys node call box),fromKeys,packed]
  rfl

theorem reflect (node : h.node i = some o) :
    run (ordinary f call box) h .reflect (.object i) =
      observed h f (o.ownKeys.map nameValue) [.effect (.keys i (.normal o.ownKeys))] := by
  rw [snapshot (ops := ordinary f call box) (Assign.ordinary_keys node call box),fromKeys,packed]
  rfl
end JsProof.Objects.Enumerate
