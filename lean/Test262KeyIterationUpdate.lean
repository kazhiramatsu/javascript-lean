import Test262KeyIterationBuild

/-! The descriptor literals have no conversion-time effects or
inherited descriptor fields. Validation precedes an ordinary or an
array-index definition. Array length itself is not writable here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open Objects
open Values (Text Datum)

inductive Site where
  | variableName (name : String)
  | arrays | strings
  deriving Repr, Lean.ToExpr

structure Fields where
  value : Option Datum := none
  getter : Option Datum := none
  enumerable : Option Bool := none
  writable : Option Bool := none
  configurable : Option Bool := none
  deriving Repr, Lean.ToExpr

inductive Setup where
  | declare (x : String) (seed : Seed)
  | update (site : Site) (name : Text) (v : Datum)
  | define (site : Site) (name : Text) (fields : Fields)
  deriving Repr, Lean.ToExpr

def Site.target (h : World) (name : Text) : Site → Option ObjectId
  | .variableName x => resolve h x
  | .arrays => if extraName name then some arrayProto else none
  | .strings => if extraName name then some stringProto else none

def descriptor (h : World) (f : Fields) : Objects.Properties.Fields × World :=
  let d : Objects.Properties.Fields := { value := f.value.map Objects.Value.primitive, enumerable := f.enumerable, writable := f.writable, configurable := f.configurable }
  match f.getter with
  | none => (d,h)
  | some v =>
    let (i,t) := h.allocate {prototype := some functionProto}
    ({d with getter := some (some i)},{t with extra :=
      {t.extra with getters := (i,v)::t.extra.getters}})

def define (h : World) (i : ObjectId) (k : Key) (f : Fields) : Option World := do
  let (fields,t) := descriptor h f
  let o ← t.node i
  guard (o.own k).isNone
  let desc ← Objects.Properties.validate o.extensible (o.own k) fields
  if t.extra.arrays.contains i && k.arrayIndex.isSome then
    let (n,w) ← Arrays.lengthOf o
    return t.setNode i (← Arrays.defineSlot o n w k desc)
  return t.setNode i (o.put k desc)

def configure (h : World) : Setup → Option World
  | .declare x seed => do
    let (i,t) ← create h seed
    return bindName t x i
  | .update site name value => do
    guard (safe name)
    let i ← site.target h name
    let k := Key.string name
    guard (!(h.extra.arrays.contains i && k.arrayIndex.isSome))
    write h i k (.primitive value)
  | .define site name fields => do
    guard (safe name)
    define h (← site.target h name) (.string name) fields

def prepare (h : World) : List Setup → Option World
  | [] => some h
  | op::ops => do prepare (← configure h op) ops

inductive Prepared : World → List Setup → World → Prop where
  | done : Prepared h [] h
  | step : configure h op = some t → Prepared t rest s → Prepared h (op::rest) s

theorem prepare_iff {h t : World} {xs : List Setup} :
    prepare h xs = some t ↔ Prepared h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons op rest ih =>
    rw [prepare,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,first,tail⟩
      exact .step first (ih.mp tail)
    · intro ok; cases ok with
      | step first rest => exact ⟨_,first,ih.mpr rest⟩

theorem accessor_identity {h : World} {f : Fields} {v : Datum} (yes : f.getter = some v) :
    (descriptor h f).1.getter = some (some h.nodes.length) ∧
    ∀ self args, invoke h.nodes.length self args (descriptor h f).2 =
      (.normal (.primitive v),(descriptor h f).2) := by
  rw [descriptor]
  dsimp only
  rw [yes]
  refine ⟨rfl,?_⟩
  intro self args
  dsimp only [invoke,Heap.allocate]
  rw [List.lookup_cons,show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]

end JsProof.Test262.KeyIteration
