import Test262DataViewPrimitive

/-! The existing closed conversion heap and ordinary/exotic dispatch
are shared with DataView. A supplied method body may additionally
return a primitive or check and increment one local exact counter.
The latter is the only mutable binding visible outside the argument. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth
open Objects Conversion
open DataViewPrimitive (Body Field Log Reply ResultHeap symbol ctor_iff)

inductive Handler where
  | constant (v : Objects.Value)
  | counted (expected : Nat) (v : Objects.Value)
  deriving Repr, Lean.ToExpr

-- The receiver projection only needs the identity of each fresh
-- function slot. A supplied body is dispatched by identity before
-- looking up the default implementation of that slot.
structure Callbacks where
  shape : DataViewPrimitive.Hooks := {}
  bodies : List (ObjectId × Handler) := []
  deriving Repr, Lean.ToExpr

structure Effects where
  calls : Nat
  log : Log

abbrev World := Heap Effects
abbrev Response := Outcome Effects Objects.Value

def forget (h : World) : ResultHeap := ⟨h.nodes,h.extra.log⟩
def lift (i : Nat) (h : ResultHeap) : World := ⟨h.nodes,i,h.extra⟩

theorem restore (h : World) : lift h.extra.calls (forget h) = h := rfl

def read (h : World) (idx : ObjectId) (key : Key) : Option Response := do
  let (c,s) ← DataViewPrimitive.read (forget h) idx key
  return (c,lift h.extra.calls s)

theorem read_iff : read h idx key = some (result,t) ↔
    ∃ u, Get DataViewPrimitive.noGetter (forget h) idx key (.object idx) 2 (result,u) ∧
      t = lift h.extra.calls (DataViewPrimitive.record u (.get key)) := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    obtain ⟨u,found,after⟩ := DataViewPrimitive.read_iff.mp step
    exact ⟨u,found,congrArg (lift _) after⟩
  · rintro ⟨u,found,rfl⟩
    have got := DataViewPrimitive.read_iff.mpr ⟨u,found,rfl⟩
    rw [read,got];rfl

def handle (h : World) : Handler → Option Response
  | .constant v => some (.normal v,h)
  | .counted expected v =>
    if h.extra.calls = expected ∧ expected < 2^53 then
      some (.normal v,{h with extra := {h.extra with calls := expected + 1}})
    else none

theorem counted_iff : handle h (.counted expected v) = some result ↔
    h.extra.calls = expected ∧ expected < 2^53 ∧
    result = (.normal v,{h with extra := {h.extra with calls := expected+1}}) := by
  constructor
  · intro ok
    rw [handle] at ok
    split at ok
    next yes => cases ok;exact ⟨yes.1,yes.2,rfl⟩
    next => cases ok
  · rintro ⟨yes,size,rfl⟩
    rw [handle,ite_eq_left ⟨yes,size⟩]

def call (p : Callbacks) (h : World) (fn self : Objects.Value)
    (args : List Objects.Value) : Option Response := do
  let .object idx := fn | none
  let body ← DataViewPrimitive.method p.shape idx
  let recorded := DataViewPrimitive.record (forget h) (.invoke idx self args)
  match p.bodies.find? (fun pair => pair.1 == idx) with
  | some (_,handler) => handle (lift h.extra.calls recorded) handler
  | none =>
    let (result,t) := DataViewPrimitive.applyBody recorded self body
    return (result,lift h.extra.calls t)

def ops (p : Callbacks) : Operations Effects :=
  ⟨read,fun h => DataViewPrimitive.callable p.shape (forget h),call p⟩

def initial (p : Callbacks) (start : Nat) := lift start (DataViewPrimitive.initial p.shape)

def primitive (p : Callbacks) (start : Nat) : Option Response :=
  Exotic.run (ops p) symbol (initial p start) (some .number) (.object 0)

def Conversion (p : Callbacks) (start : Nat) (result : Response) :=
  Exotic.Converts (ops p) symbol (initial p start) (some .number) (.object 0) result

theorem primitive_iff : primitive p i = some r ↔ Conversion p i r := Exotic.run_iff

theorem unique (a : Conversion p i r) (b : Conversion p i t) : r = t :=
  Option.some.inj ((primitive_iff.mpr a).symm.trans (primitive_iff.mpr b))

theorem no_object (ok : Conversion p i (.normal v,h)) : IsPrimitive v :=
  Exotic.Converts.primitive ok

inductive Fault where
  | typeError | rangeError | syntaxError | custom | harness
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Output (A : Type) := Except Fault A

def observe (h : World) : Objects.Completion Objects.Value → Option (Output Objects.Value)
  | .normal v => some (.ok v)
  | .typeError => some (.error .typeError)
  | .throwValue (.object idx) => do
    let ctor ← DataViewPrimitive.actualCtor (forget h) idx
    if ctor = DataViewPrimitive.Exception.custom.ctor then return .error .custom
    if ctor = DataViewPrimitive.Exception.harness.ctor then return .error .harness
    none
  | .throwValue _ => none

theorem custom_iff : observe h (.throwValue (.object idx)) = some (.error .custom) ↔
    ∃ t, Get DataViewPrimitive.noGetter (forget h) idx DataViewPrimitive.constructorKey
      (.object idx) 2 (.normal (.object DataViewPrimitive.Exception.custom.ctor),t) := by
  rw [← ctor_iff,observe]
  constructor
  · intro ok
    obtain ⟨ctor,run,rest⟩ := Assign.bind_some_iff.mp ok
    by_cases same : ctor = DataViewPrimitive.Exception.custom.ctor
    · rw [same] at run; exact run
    rw [ite_eq_right same] at rest
    split at rest <;> cases rest
  · intro hit; rw [hit]; rfl

end JsProof.Test262.BigIntWidth
