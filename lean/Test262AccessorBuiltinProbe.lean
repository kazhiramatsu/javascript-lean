import Test262AccessorBuiltinRealm

/-!
A primitive literal or a genuine matching built-in constructor supplies the base. Each step retains the distinction between an ordinary call and a length read. All successful comparisons skip their failure diagnostics and pass the updated wrapper heap to the next condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorBuiltin
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)
open Values (Number)

inductive Input where
  | bool (b : Bool)
  | one
  | decimal
  | sample
  deriving Lean.ToExpr, DecidableEq

def Input.value : Input → V
  | .bool b => flag b
  | .one => num 1
  | .decimal => .primitive (.number fractional)
  | .sample => str "abc123"

def Input.brand : Input → Brand
  | .bool _ => .boolean
  | .one | .decimal => .number
  | .sample => .string

inductive OperationName where
  | toString | fixed | charAt (i : Nat) | length
  deriving Lean.ToExpr, DecidableEq

def OperationName.name : OperationName → String
  | .toString => "toString"
  | .fixed => "toFixed"
  | .charAt _ => "charAt"
  | .length => "length"

def OperationName.args : OperationName → List V
  | .charAt i => [num i]
  | .fixed => [num 5]
  | _ => []

structure Probe where
  input : Input
  boxed : Bool
  bracket : Bool
  action : OperationName
  expected : V
  deriving Lean.ToExpr, DecidableEq

def Probe.key (p : Probe) : Key :=
  if p.bracket then .string (ascii p.action.name) else GeneratorMeta.key p.action.name

theorem bracket_key (p : Probe) : p.key = key p.action.name := by
  unfold Probe.key
  split <;> rfl

def available (h : World) (b : Brand) :=
  ObjectBox.lookup h b.label = some (.object b.ctor) ∧
  ObjectBox.read h b.ctor (key "prototype") = some (.object b.prototype)

instance (h : World) (b : Brand) : Decidable (available h b) :=
  inferInstanceAs (Decidable (_ ∧ _))

def receive (p : Probe) (h : World) : Option (V × World) := do
  if p.boxed then
    guard (available h p.input.brand)
    ObjectBox.applyObject h .construct p.input.value
  else pure (p.input.value,h)

def Received (p : Probe) (h : World) (v : V) (t : World) :=
  if p.boxed then available h p.input.brand ∧ ObjectBox.Applied h .construct p.input.value v t
  else (p.input.value,h) = (v,t)

theorem receive_iff : receive p h = some (v,t) ↔ Received p h v t := by
  unfold receive Received
  split
  · constructor
    · intro ok
      obtain ⟨_,seen,ran⟩ := unpack ok
      rw [guard] at seen
      split at seen
      · exact ⟨by assumption,ObjectBox.apply_iff.mp ran⟩
      · cases seen
    · rintro ⟨found,created⟩
      rw [guard,ite_eq_left found]
      exact ObjectBox.apply_iff.mpr created
  · exact ⟨Option.some.inj,fun a => congrArg some a⟩

def getOrCall (p : Probe) (h : World) (v : V) :=
  if p.action = .length then Objects.Invocation.getV ops h v p.key
  else Objects.Invocation.invoke ops h v p.key p.action.args

def Performed (p : Probe) (h : World) (v : V) (out : Reply) :=
  if p.action = .length then Objects.Invocation.Retrieved ops h v p.key out
  else Objects.Invocation.Invoked ops h v p.key p.action.args out

theorem operation_iff : getOrCall p h v = some out ↔ Performed p h v out := by
  unfold getOrCall Performed
  split
  · exact Objects.Invocation.getV_iff
  · exact Objects.Invocation.invoke_iff

def step (p : Probe) (h : World) : Option World := do
  let (v,t) ← receive p h
  let (.normal result,u) ← getOrCall p t v | none
  guard (ObjectBox.strict result p.expected)
  pure u

def Step (p : Probe) (h t : World) :=
  ∃ v u result, Received p h v u ∧ Performed p u v (.normal result,t) ∧
    ObjectBox.strict result p.expected = true

theorem step_iff : step p h = some t ↔ Step p h t := by
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,received,ok⟩ := unpack ok
    obtain ⟨⟨status,w⟩,ran,ok⟩ := unpack ok
    cases status with
    | normal result =>
      obtain ⟨_,seen,eq⟩ := unpack ok
      cases eq
      rw [guard] at seen
      split at seen
      · exact ⟨v,u,result,receive_iff.mp received,operation_iff.mp ran,by assumption⟩
      · cases seen
    | _ => cases ok
  · rintro ⟨v,u,result,received,ran,eq⟩
    refine repack (receive_iff.mpr received) (repack (operation_iff.mpr ran) ?_)
    have pass : guard (ObjectBox.strict result p.expected) = some () := by
      rw [guard,ite_eq_left eq]
      rfl
    exact repack pass rfl

def steps : List Probe → World → Option World
  | [],h => some h
  | p::ps,h => do steps ps (← step p h)

inductive Steps : List Probe → World → World → Prop
  | done : Steps [] h h
  | more : Step p h u → Steps ps u t → Steps (p::ps) h t

theorem steps_iff : steps ps h = some t ↔ Steps ps h t := by
  induction ps generalizing h with
  | nil =>
    constructor
    · intro eq; cases eq; exact .done
    · intro ok; cases ok; rfl
  | cons p ps ih =>
    constructor
    · intro ok
      obtain ⟨u,one,rest⟩ := unpack ok
      exact .more (step_iff.mp one) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact repack (step_iff.mpr first) (ih.mpr rest)

theorem Steps.unique {ps h t u} (a : Steps ps h t) (b : Steps ps h u) : t = u :=
  Option.some.inj ((steps_iff.mpr a).symm.trans (steps_iff.mpr b))

end JsProof.Test262.AccessorBuiltin
