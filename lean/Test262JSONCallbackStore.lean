import Test262JSONCallbackHooks

/-! Ordinary object literals with data entries and getter definitions.
Preserve aliases in array and object slots. A function object and its
closed body have the same fresh identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCallback
open Objects
open GeneratorMeta (V ascii)
open Values (Text)
open JSONStringValue (Term)
open JSONMethodState (State asPlain extend)
open Objects.Assign (bind_some_iff)

structure World where
  heap : State
  table : Table

def initial : World := ⟨JSONMethodState.initial,[]⟩

def localValue (w : World) (x : String) := JSONStringRealm.localValue (asPlain w.heap) x

def bindName (w : World) (x : String) (v : V) : World :=
  let s := w.heap
  let facts := {s.extra.facts with locals := (x,v)::s.extra.facts.locals}
  {w with heap := {s with extra := {s.extra with facts}}}

def register (w : World) (body : Body) : ObjectId × World :=
  let id := w.heap.nodes.length
  let updated := (JSONStringValue.addFunction (asPlain w.heap)).2
  (id,⟨extend w.heap updated,(id,body)::w.table⟩)

theorem registered (w : World) (body : Body) :
    let (fn,t) := register w body
    lookup t.table fn = some body ∧ JSONStringRealm.callable (asPlain t.heap) fn = true := by
  dsimp only [register]
  constructor
  · rw [lookup,List.find?_cons,decide_eq_true (Eq.refl _)]
    rfl
  · rw [JSONMethodState.retract]
    exact JSONStringValue.function (s := asPlain w.heap) rfl

inductive Expr where
  | term (v : Term)
  | fn (body : Body)
  | getter (body : Body)
  | record (entries : List (Text × Expr))
  deriving Repr, Lean.ToExpr

abbrev Eval := World → Expr → Option (V × World)

def describe (run : Eval) (s : World) : Expr → Option (Descriptor × World)
  | .getter body =>
    let (id,t) := register s body
    some (.accessor (some id) none true true,t)
  | expr => do
    let (value,t) ← run s expr
    return (.fresh value,t)

def fields (run : Eval) (w : World) (o : Object) :
    List (Text × Expr) → Option (Object × World)
  | [] => some (o,w)
  | (k,v)::tail => do
    guard (k != ascii "__proto__")
    let (d,t) ← describe run w v
    fields run t (o.put (.string k) d) tail

def eval : Nat → Eval
  | 0,_,_ => none
  | _+1,w,.term expr => do
    let (v,t) ← JSONMethodState.literal w.heap expr
    return (v,{w with heap := t})
  | _+1,w,.fn body =>
    let (id,t) := register w body
    some (.object id,t)
  | _+1,_,.getter _ => none
  | n+1,w,.record entries => do
    let (o,t) ← fields (eval n) w (Reviver.fresh 0) entries
    let (id,h) := t.heap.allocate o
    return (.object id,{t with heap := h})

abbrev evaluate := eval 32

theorem field_defined {run w o k expr rest answer}
    (ok : fields run w o ((k,expr)::rest) = some answer) :
    ∃ d t, describe run w expr = some (d,t) ∧
      (o.put (.string k) d).own (.string k) = some d ∧
      fields run t (o.put (.string k) d) rest = some answer := by
  rw [fields] at ok
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨d,t⟩,defined,tail⟩ := bind_some_iff.mp ok
  exact ⟨d,t,defined,Object.own_put ..,tail⟩

theorem accessor {run w body d t}
    (ok : describe run w (.getter body) = some (d,t)) :
    ∃ fn, d = .accessor (some fn) none true true ∧ lookup t.table fn = some body ∧
      JSONStringRealm.callable (asPlain t.heap) fn = true := by
  rw [describe] at ok
  dsimp only at ok
  cases ok
  exact ⟨_,rfl,registered w body⟩

end JsProof.Test262.JSONCallback
