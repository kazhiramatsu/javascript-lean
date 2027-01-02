import FlowKeyedEffectsEdits

/-!
The done getter runs on every traced next, the value getter only for
items actually delivered. A changing iterator may edit its source on
the final pull, even when no value is delivered.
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


def openKeys (arg : Protocol) : Plan Unit :=
  .read fun s =>
  insist (!s.opened) <|
  (edits arg.callKeys).bind fun _ =>
    .read fun t => .write {t with opened := true} <|
    match arg.feed with
    | .forbidden => .blocked "unsupported keys call"
    | .tracing o => edit (.log o.readNext)
    | _ => .done ()

theorem open_eq (arg : Protocol) (s : Effects) :
    store (openKeys arg) s = beginKeys arg s := by
  unfold openKeys beginKeys
  rw [store_read,store_test]
  apply continue_eq;intro _
  rw [store_then,edits_eq]
  cases arg.feed <;> rfl

def traced (o : Traced) : Plan (Option V) :=
  (edit (.log o.callNext)).bind fun _ =>
  (edit (.log o.readDone)).bind fun _ =>
  .read fun t =>
  match atSlot o.values t.index with
  | none => .write t.finish (.done none)
  | some d =>
    (edit (.log o.readValue)).bind fun _ =>
    .read fun z => .write z.next (.done (some (.primitive d)))

theorem traced_eq (o : Traced) (s : Effects) :
    effect (traced o) s = some (traceStep o s) := by
  rw [traced,resume,edit_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,edit_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [effect,traceStep]
  dsimp only [applyEdit,Effects.log]
  cases atSlot o.values s.index <;> rfl

theorem skips_value {o : Traced} (endOfInput : atSlot o.values s.index = none)
    {a : Option V} (hit : Trace (traced o) s a t) :
    a = none ∧ t.events = s.events ++ [o.callNext,o.readDone] ∧ t.index = s.index := by
  have ok := end_getter endOfInput
  rw [Trace,trace_iff,traced_eq,Option.some.injEq] at hit
  rw [hit] at ok;exact ok

theorem reads_value {o : Traced} {d : Datum} (item : atSlot o.values s.index = some d)
    {a : Option V} (hit : Trace (traced o) s a t) :
    a = some (.primitive d) ∧ t.events = s.events ++ [o.callNext,o.readDone,o.readValue] ∧
      t.index = s.index+1 := by
  have ok := value_getter item
  rw [Trace,trace_iff,traced_eq,Option.some.injEq] at hit
  rw [hit] at ok;exact ok

def changing (src : Changing) : Plan (Option V) :=
  .read fun s =>
  (if src.onlyFirst && s.index != 0 then (.done () : Plan Unit) else edits src.thenDo).bind fun _ =>
    .read fun t =>
    if decide (s.index ≥ src.limit.getD src.values.length) then .write t.next.finish (.done none)
    else .write t.next (.done (some (.primitive ((atSlot src.values s.index).getD .undef))))

theorem changing_eq (src : Changing) (s : Effects) :
    effect (changing src) s = some (changeStep src s) := by
  rw [changing,effect,changeStep]
  split
  · rw [Flow.Linear.sequence,effect]
    dsimp only [Bind.bind,Option.bind]
    rw [effect];split <;> rfl
  · rw [resume,edits_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [effect];split <;> rfl

def generator (steps : List (List Edit × Datum)) : Plan (Option V) :=
  .read fun s =>
  match atSlot steps s.index with
  | none => .write s.finish (.done none)
  | some (es,d) =>
    (edits es).bind fun _ => .read fun t => .write t.next (.done (some (.primitive d)))

theorem generator_eq (steps : List (List Edit × Datum)) (s : Effects) :
    effect (generator steps) s = some (genStep steps s) := by
  rw [generator,effect,genStep]
  cases atSlot steps s.index with
  | none => rfl
  | some pair => cases pair;dsimp only;rw [resume,edits_eq];rfl

end JsProof.Test262.KeyedEffectsComposition
