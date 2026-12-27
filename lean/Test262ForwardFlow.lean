import Test262ForwardDispatch

/-! The return expression is a nonempty short-circuit conjunction of
calls. Each conjunct receives the heap left by its predecessor. A call
used as a statement can instead read an updated outer binding. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ForwardScripts
open Objects Values

def Observation.apply (h : Realm) (v : V) : Observation → Option V
  | .value => some v
  | .negated => some (ArrayCallback.boolean (!ArrayCallback.truth v))
  | .equals s => do
    return ArrayCallback.boolean (ArrayScripts.strict v (← DescriptorScripts.scalarValue s))
  | .length n => do
    let .object i := v | none
    let len ← FrameScripts.read h i Assign.lengthKey
    return ArrayCallback.boolean (ArrayScripts.strict len (ArrayCallback.indexValue n))

def Part.eval (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (h : Realm) (part : Part) : Option (V × Realm) := do
  let (.normal v,t) ← part.call.run strict functions m h | none
  return (← part.observe.apply t v,t)

def sequence (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (v : V) (h : Realm) : List Part → Option (V × Realm)
  | [] => some (v,h)
  | p :: ps => do
    if !ArrayCallback.truth v then return (v,h)
    let (x,t) ← p.eval strict functions m h
    sequence strict functions m x t ps

def outerValue (h : Realm) : Option String → Option V
  | none => some .undef
  | some name => FrameScripts.lookup h name

def Return.eval (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (h : Realm) : Return → Option (V × Realm)
  | .expression first rest => do
    let (v,t) ← first.eval strict functions m h
    ForwardScripts.sequence strict functions m v t rest
  | .sequence first readOuter => do
    let (.normal _,t) ← first.run strict functions m h | none
    return (← outerValue t readOuter,t)

def Observed (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (h : Realm) (p : Part) (v : V) (t : Realm) : Prop :=
  ∃ x, Invoked strict functions m h p.call (.normal x,t) ∧ p.observe.apply t x = some v

inductive Sequence (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame) :
    V → Realm → List Part → V → Realm → Prop
  | done : Sequence strict functions m v h [] v h
  | stop : ArrayCallback.truth v = false → Sequence strict functions m v h (p :: ps) v h
  | next : ArrayCallback.truth v = true → Observed strict functions m h p x t →
      Sequence strict functions m x t ps y u → Sequence strict functions m v h (p :: ps) y u

inductive Returned (strict : Bool) (functions : FrameScripts.Table) (m : ArgumentScripts.Frame)
    (h : Realm) : Return → V → Realm → Prop
  | expression : Observed strict functions m h p v t → Sequence strict functions m v t ps y u →
      Returned strict functions m h (.expression p ps) y u
  | sequence : Invoked strict functions m h which (.normal v,t) → outerValue t name = some x →
      Returned strict functions m h (.sequence which name) x t

variable {strict : Bool} {h t : Realm} {m : ArgumentScripts.Frame}
  {functions : FrameScripts.Table} {v x : V} {p : Part} {ps : List Part} {r : Return}

theorem observed_iff :
    p.eval strict functions m h = some (v,t) ↔ Observed strict functions m h p v t := by
  constructor
  · intro ok
    obtain ⟨⟨out,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | normal y =>
      obtain ⟨_,seen,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨_,invoke_iff.mp ran,seen⟩
    | _ => cases rest
  · rintro ⟨y,ran,observed⟩
    exact Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr ran,Assign.bind_some_iff.mpr ⟨_,observed,rfl⟩⟩

theorem sequence_iff :
    sequence strict functions m v h ps = some (x,t) ↔ Sequence strict functions m v h ps x t := by
  constructor
  · induction ps generalizing v h with
    | nil => intro ok; cases ok; exact .done
    | cons p ps ih =>
      intro ok
      rw [sequence] at ok
      cases live : ArrayCallback.truth v with
      | false => rw [live] at ok; cases ok; exact .stop live
      | true =>
        rw [live] at ok
        obtain ⟨⟨y,u⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
        exact .next live (observed_iff.mp seen) (ih rest)
  · intro steps
    induction steps with
    | done => rfl
    | stop no => rw [sequence,no]; rfl
    | next yes observed _ ih =>
      rw [sequence,yes]
      exact Assign.bind_some_iff.mpr ⟨_,observed_iff.mpr observed,ih⟩

theorem returned_iff :
    r.eval strict functions m h = some (v,t) ↔ Returned strict functions m h r v t := by
  constructor
  · intro ok
    cases r with
    | expression =>
      obtain ⟨⟨x,u⟩,seen,rest⟩ := Assign.bind_some_iff.mp ok
      exact .expression (observed_iff.mp seen) (sequence_iff.mp rest)
    | sequence =>
      obtain ⟨⟨out,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
      cases out with
      | normal =>
        obtain ⟨_,read,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact .sequence (invoke_iff.mp ran) read
      | _ => cases rest
  · intro steps
    cases steps with
    | expression observed flow =>
      exact Assign.bind_some_iff.mpr ⟨_,observed_iff.mpr observed,sequence_iff.mpr flow⟩
    | sequence ran read =>
      exact Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr ran,Assign.bind_some_iff.mpr ⟨_,read,rfl⟩⟩

theorem Returned.first (done : Returned strict functions m h r v t) :
    ∃ method result u, Invoked strict functions m h method (.normal result,u) := by
  cases done with
  | expression observed _ =>
    obtain ⟨_,ran,_⟩ := observed
    exact ⟨_,_,_,ran⟩
  | sequence ran _ => exact ⟨_,_,_,ran⟩

end JsProof.Test262.ForwardScripts
