import Test262IteratorNestedResumeEntry

/-! A bare arrow selects a method. A pair also supplies the fallback
callback after an expected, caught TypeError. Indexed access is checked
on the stored pair on both sides of each call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorNestedResume
open Objects
open IteratorTrace (Memory Cell arrayProto)
open IteratorPlan (Method Callback staticRead static_get)
open GeneratorMeta (V guarded)

structure Entry where
  method : Method
  fallback : Option Callback
  deriving Repr, Lean.ToExpr

structure Route where
  pair : ObjectId
  second : ObjectId
  deriving Repr, Lean.ToExpr

structure Row where
  entry : Entry
  first : ObjectId
  route : Option Route
  deriving Repr, Lean.ToExpr

def Row.item (r : Row) : V :=
  match r.route with
  | some a => .object a.pair
  | none => .object r.first

def arrow (h : Memory) := h.allocate IteratorShape.ordinaryFunction

def tuple (a b : ObjectId) :=
  Arrays.literal (some arrayProto) [some (.object a),some (.object b)]

def allocate (h : Memory) (e : Entry) : Option (Row × Memory) := do
  let (a,t) := arrow h
  if e.fallback.isSome then
    let (b,u) := arrow t
    let slots ← tuple a b
    let (i,v) := u.allocate slots
    return (⟨e,a,some ⟨i,b⟩⟩,v)
  else return (⟨e,a,none⟩,t)

def pack (h : Memory) : List Entry → Option (List Row × Memory)
  | [] => some ([],h)
  | e :: es => do
    let (x,t) ← allocate h e
    let (xs,u) ← pack t es
    return (x :: xs,u)

inductive Packed : Memory → List Entry → List Row → Memory → Prop where
  | stop : Packed h [] [] h
  | more : allocate h e = some (x,t) → Packed t es xs u → Packed h (e::es) (x::xs) u

theorem packed {h entries rows u} (ok : pack h entries = some (rows,u)) : Packed h entries rows u := by
  induction entries generalizing h rows with
  | nil => cases ok; exact .stop
  | cons e es ih =>
    rw [pack] at ok
    obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,built,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .more made (ih built)

def start (es : List Entry) : Option (List Row × Memory) := do
  let (rs,h) ← pack IteratorCrossBrand.initial es
  return (rs,← IteratorLazy.select h (rs.map Row.item))

def Started (es : List Entry) (rs : List Row) (t : Memory) := ∃ h,
  Packed IteratorCrossBrand.initial es rs h ∧ IteratorLazy.Selected h (rs.map Row.item) t

theorem started {es rs t} (ok : start es = some (rs,t)) : Started es rs t := by
  unfold start at ok
  obtain ⟨⟨_,_⟩,items,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,select,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,packed items,IteratorLazy.selected select⟩

def index (h : Memory) (i k fn : ObjectId) : Bool :=
  decide (staticRead h i (Assign.indexKey k) = some (.object fn))

theorem index_get {h i k fn} (ok : index h i k fn = true) :
    ∀ ops : Calls Cell, Get ops h i (Assign.indexKey k) (.object i) h.nodes.length
      (.normal (.object fn),h) := static_get (of_decide_eq_true ok)

def selector (h : Memory) (r : Row) :=
  match r.route with
  | some a => index h a.pair 0 r.first
  | none => r.entry.fallback.isNone

def callable (h : Memory) (m : Method) :=
  decide (staticRead h m.id (GeneratorMeta.key "call") = some (.object IteratorCrossBrand.callId))

theorem call_read {h m} (ok : callable h m = true) :
    ∀ ops : Calls Cell, Get ops h m.id (GeneratorMeta.key "call") (.object m.id) h.nodes.length
      (.normal (.object IteratorCrossBrand.callId),h) := static_get (of_decide_eq_true ok)

end JsProof.Test262.IteratorNestedResume
