import Test262IteratorInputsDispatch

/-! Capture the actual intrinsic from the method holder. In an
explicit .call or .bind, the receiver expression is evaluated later.
Only normal arguments to .bind can reach assert.throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInputs
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorPlan (Method iterProto staticRead static_get)
open IteratorTrace (Memory Response Cell)

inductive Style where
  | direct | explicitCall | bound
  deriving Repr, Lean.ToExpr

structure Request where
  style : Style
  method : Method
  receiver : Atom
  arg : Option Atom
  seed : Option Datum
  deriving Repr, Lean.ToExpr

def intrinsicAt (h : Memory) (i : ObjectId) (m : Method) : Bool :=
  decide (staticRead h i (key m.label) = some (.object m.id))

def Lookup (h : Memory) (i : ObjectId) (m : Method) :=
  Get hooks.call h i (key m.label) (.object i) h.nodes.length (.normal (.object m.id),h)

theorem lookup_ok {h i m} (hit : intrinsicAt h i m = true) : Lookup h i m :=
  static_get (of_decide_eq_true hit) hooks.call

def receive (s : State) (q : Request) : Option Result :=
  match q.style with
  | .direct => do
    let (.normal (.object i),t) ← demand s q.receiver | none
    guard (intrinsicAt t.heap i q.method)
    return (.normal (.object i),t)
  | .bound | .explicitCall => do
    guard (intrinsicAt s.heap iterProto q.method)
    demand s q.receiver

def Received (s : State) (q : Request) (out : Result) :=
  demand s q.receiver = some out ∧
    match q.style with
    | .direct => ∃ i, out.1 = .normal (.object i) ∧ Lookup out.2.heap i q.method
    | .bound | .explicitCall => Lookup s.heap iterProto q.method

theorem received {s q out} (ok : receive s q = some out) : Received s q out := by
  rw [receive] at ok
  unfold Received
  cases style : q.style <;> rw [style] at ok
  · obtain ⟨⟨tag,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨_,yes,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact ⟨hit,i,rfl,lookup_ok (guarded yes)⟩
      | _ => cases rest
    | _ => cases rest
  all_goals
    obtain ⟨_,yes,hit⟩ := Assign.bind_some_iff.mp ok
    exact ⟨hit,lookup_ok (guarded yes)⟩

def args (s : State) (q : Request) : Option (List V × State) := do
  match q.arg with
  | none => return ([],s)
  | some exp =>
    let (.normal v,t) ← demand s exp | none
    return (v :: q.seed.toList.map Objects.Value.primitive,t)

def first (xs : List V) := xs.headD .undef
def second (xs : List V) := xs.tail.head?

def call (m : Method) : BoundForward.Call Cell :=
  fun h _ self xs => dispatch context 4 m h self (first xs) (second xs)

def apply (q : Request) (h : Memory) (self : V) (xs : List V) : Option Response :=
  match q.style with
  | .bound =>
    let b : BoundForward.Binding := ⟨q.method.id,self,xs⟩
    b.invoke (call q.method) h .undef []
  | .direct | .explicitCall => call q.method h q.method.id self xs

theorem application {q h self xs out} (ok : apply q h self xs = some out) :
    Dispatched context 4 q.method h self (first xs) (second xs) out := by
  rw [apply] at ok
  split at ok
  · have ordered := BoundForward.forwarded.mp ok
    dsimp only at ordered
    rw [List.append_nil] at ordered
    exact dispatched ordered
  all_goals exact dispatched ok

def invoke (s : State) (q : Request) : Option Result := do
  let (tag,t) ← receive s q
  match tag with
  | .typeError =>
    match q.style with
    | .explicitCall => return (.typeError,t)
    | _ => none
  | .throwValue _ => none
  | .normal v =>
    let (xs,u) ← args t q
    let r ← apply q u.heap v xs
    return lift u r

inductive Invoked (s : State) (q : Request) : Result → Prop where
  | early : Received s q (.typeError,t) → q.style = .explicitCall → Invoked s q (.typeError,t)
  | dispatched : Received s q (.normal v,t) → args t q = some (xs,u) →
      Dispatched context 4 q.method u.heap v (first xs) (second xs) r →
      Invoked s q (lift u r)

theorem invoked {s q out} (ok : invoke s q = some out) : Invoked s q out := by
  obtain ⟨⟨tag,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | typeError =>
    change (match q.style with
      | .explicitCall => some (.typeError,t)
      | _ => none) = some out at rest
    split at rest
    · cases rest; exact .early (received got) (by assumption)
    · cases rest
  | throwValue => cases rest
  | normal v =>
    obtain ⟨⟨xs,u⟩,read,tail⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨r,applied,eq⟩ := Assign.bind_some_iff.mp tail
    cases eq
    exact .dispatched (received got) read (application applied)

end JsProof.Test262.IteratorInputs
