import Test262RegExpSplitValue

/-! Result records keep data and throwing getters distinct. A returned
array is newly allocated. A returned name retains its original object
identity. Every capture is stored as a value without text conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open Values (Datum)
open StringScripts (World raiseError)
open RegExpClosures (Reply)

inductive Cell where
  | data (e : Expr)
  | poison
  deriving Lean.ToExpr

abbrev Fields := List (Key × Cell)

def throwing : StringScripts.Body := ⟨none,.raise⟩

def markPoison (fn : ObjectId) (h : World) : World :=
  {h with extra.bodies := (fn,throwing) :: h.extra.bodies}

def field : RegExpResult.Builder Cell
  | x,.poison =>
    let (fn,t) := x.heap.allocate (StringScripts.proto RegExpIterator.functionPrototype)
    some (.accessor (some fn) none true true,x.withHeap (markPoison fn t))
  | x,.data e => do
    let (v,t) ← evaluate x.heap e
    return (.fresh v,x.withHeap t)

theorem field_data (ok : field x (.data e) = some (d,t)) :
    ∃ v u, Evaluated x.heap e v u ∧ d = .fresh v ∧ t = x.withHeap u := by
  rw [field] at ok
  obtain ⟨⟨v,u⟩,read,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨v,u,evaluated read,rfl,rfl⟩

theorem field_getter (ok : field x .poison = some (d,t)) :
    ∃ fn, d = .accessor (some fn) none true true ∧ x.heap.node fn = none ∧
      StringScripts.user t.heap fn = some throwing := by
  cases ok
  refine ⟨_,rfl,x.heap.allocate_fresh (StringScripts.proto RegExpIterator.functionPrototype),?_⟩
  dsimp only [StringScripts.user,RegExpResult.Frame.withHeap,RegExpResult.Frame.heap,markPoison]
  rw [List.find?_cons]
  dsimp only
  rw [show (x.env.heap.nodes.length == x.env.heap.nodes.length) = true from Nat.beq_refl _]
  rfl

inductive Exit where
  | value (expr : Expr)
  | record (fields : Fields)
  | array (items : List Datum)
  | raise
  deriving Lean.ToExpr

def array (items : List Datum) :=
  Arrays.literal (some 1) (items.map fun d => some (.primitive d))

def finish (h : World) : Exit → Option Reply
  | .raise => some (raiseError h)
  | .value e => do
    let (v,t) ← evaluate h e
    return (.normal v,t)
  | .record fields => do
    let (i,x) ← RegExpResult.literal field (RegExpResult.start h) fields
    return (.normal (.object i),x.heap)
  | .array items => do
    let (i,t) := h.allocate (← array items)
    return (.normal (.object i),t)

inductive Finished (h : World) : Exit → Reply → Prop where
  | raise : Finished h .raise (raiseError h)
  | value : Evaluated h e v t → Finished h (.value e) (.normal v,t)
  | record : RegExpResult.Literal field (RegExpResult.start h) fields i x →
      Finished h (.record fields) (.normal (.object i),x.heap)
  | array : array items = some o → h.allocate o = (i,t) → h.node i = none →
      Finished h (.array items) (.normal (.object i),t)

theorem finished (ok : finish h exit = some out) : Finished h exit out := by
  cases exit with
  | raise => cases ok;exact .raise
  | value =>
    rw [finish] at ok
    obtain ⟨⟨v,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .value (evaluated hit)
  | record =>
    rw [finish] at ok
    obtain ⟨⟨i,x⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .record (RegExpResult.built hit)
  | array =>
    rw [finish] at ok
    obtain ⟨o,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .array hit rfl (h.allocate_fresh o)

end JsProof.Test262.RegExpSplitDynamic
