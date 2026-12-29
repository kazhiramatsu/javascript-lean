import Test262IteratorBindingRealm

/-! A factory argument is evaluated before entering its body.
assert.throws(TypeError, factory(value)) invokes the bound function.
The bare expression factory(value) evaluates only the factory call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorBinding
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory root data)
open IteratorInputs (Atom State demand context dispatch Dispatched Lookup)
open IteratorPlan (Apply iterProto)

def error (out : IteratorTrace.Response) : Bool :=
  match out with
  | (.typeError,h) => !(data h).invalid
  | _ => false

theorem error_is {out} (ok : error out = true) :
    out.1 = .typeError ∧ (data out.2).invalid = false := by
  obtain ⟨tag,h⟩ := out
  cases tag with
  | typeError =>
    rw [error,Bool.not_eq_true'] at ok
    exact ⟨rfl,ok⟩
  | _ => cases ok

def receiver (h : Memory) (value : V) (shorthand : Bool) : V × Memory :=
  if shorthand then
    let (id,t) := h.allocate {prototype := some root, properties := [(Keyed.Constructor.nextKey,.fresh value)]}
    (.object id,t)
  else (value,h)

def bindTo (h : Memory) (a : Apply) (value : V) (shorthand : Bool) : Option Bound := do
  guard (IteratorInputs.intrinsicAt h iterProto a.method)
  guard (decide (IteratorPlan.staticRead h a.method.id bindKey = some (.object bindId)))
  let (self,t) := receiver h value shorthand
  let arg ← IteratorLazy.argument a.arg
  bind t a.method self arg

def BoundTo (h : Memory) (a : Apply) (value : V) (shorthand : Bool) (b : Bound) :=
  Lookup h iterProto a.method ∧
  Get IteratorInputs.hooks.call h a.method.id bindKey (.object a.method.id) h.nodes.length
    (.normal (.object bindId),h) ∧
  ∃ arg, IteratorLazy.argument a.arg = some arg ∧
    Captured (receiver h value shorthand).2 a.method (receiver h value shorthand).1 arg b

theorem bound_to {h a v short b} (ok : bindTo h a v short = some b) : BoundTo h a v short b := by
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨arg,got,created⟩ := Assign.bind_some_iff.mp rest
  exact ⟨IteratorInputs.lookup_ok (guarded hit),IteratorPlan.static_get
    (of_decide_eq_true (guarded method)) _,arg,got,captured created⟩

inductive Mode where
  | direct | bindReceiver | bindNext
  deriving Repr, Lean.ToExpr

inductive Test where
  | direct (self arg : Atom) (typeError : Bool)
  | factory (value : Atom) (expect : Option Bool)
  deriving Repr, Lean.ToExpr

def direct (s : State) (a : Apply) (self arg : Atom) (typeError : Bool) : Option State := do
  let (.normal (.object i),t) ← demand s self | none
  let (.normal x,u) ← demand t arg | none
  guard (IteratorInputs.intrinsicAt u.heap i a.method)
  let out ← dispatch context 4 a.method u.heap (.object i) x none
  guard (error out && typeError)
  return {u with heap := out.2}

def Direct (s : State) (a : Apply) (self arg : Atom) (typeError : Bool) (z : State) :=
  ∃ i t x u out, demand s self = some (.normal (.object i),t) ∧
    demand t arg = some (.normal x,u) ∧ Lookup u.heap i a.method ∧
    Dispatched context 4 a.method u.heap (.object i) x none out ∧
    out.1 = .typeError ∧ (data out.2).invalid = false ∧ typeError = true ∧
    z = {u with heap := out.2}

theorem directed {s a self arg want z} (ok : direct s a self arg want = some z) :
    Direct s a self arg want z := by
  obtain ⟨⟨tag,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨⟨reply,u⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
      cases reply with
      | normal x =>
        obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨out,ran,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨_,checked,eq⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨yes,trueError⟩ := Bool.and_eq_true_iff.mp (guarded checked)
        obtain ⟨failed,clean⟩ := error_is yes
        cases eq
        exact ⟨i,t,x,u,out,first,second,IteratorInputs.lookup_ok (guarded hit),
          IteratorInputs.dispatched ran,failed,clean,trueError,rfl⟩
      | _ => cases rest
    | _ => cases rest
  | _ => cases rest

def factory (s : State) (a : Apply) (short : Bool) (v : Atom)
    (expect : Option Bool) : Option State := do
  let (.normal x,t) ← demand s v | none
  let b ← bindTo t.heap a x short
  match expect with
  | none => return {t with heap := b.heap}
  | some typeError =>
    let out ← b.binding.invoke (IteratorInputs.call a.method) b.heap .undef []
    guard (error out && typeError)
    return {t with heap := out.2}

def Factory (s : State) (a : Apply) (short : Bool) (v : Atom)
    (expect : Option Bool) (z : State) :=
  ∃ x t b, demand s v = some (.normal x,t) ∧ BoundTo t.heap a x short b ∧
    match expect with
    | none => z = {t with heap := b.heap}
    | some typeError => ∃ arg out, IteratorLazy.argument a.arg = some arg ∧
      Dispatched context 4 a.method b.heap (receiver t.heap x short).1 arg none out ∧
      out.1 = .typeError ∧ (data out.2).invalid = false ∧ typeError = true ∧
      z = {t with heap := out.2}

theorem via_factory {s a short v expect z} (ok : factory s a short v expect = some z) :
    Factory s a short v expect z := by
  obtain ⟨⟨tag,t⟩,value,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal x =>
    obtain ⟨b,made,tail⟩ := Assign.bind_some_iff.mp rest
    have okBind := bound_to made
    refine ⟨x,t,b,value,okBind,?_⟩
    cases expect with
    | none => cases tail; exact rfl
    | some want =>
      obtain ⟨out,ran,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨_,check,eq⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨yes,actual⟩ := Bool.and_eq_true_iff.mp (guarded check)
      obtain ⟨failed,clean⟩ := error_is yes
      obtain ⟨arg,given,capturedCall⟩ := okBind.2.2
      cases eq
      exact ⟨arg,out,given,forwarded capturedCall ran,failed,clean,actual,rfl⟩
  | _ => cases rest

end JsProof.Test262.IteratorBinding
