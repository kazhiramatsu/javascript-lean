import Test262ClassPrivateEvalContext

/-!
An eval invocation takes its lexical scope from the selected method
or field initializer. Private slot lookup takes its object from the
actual receiver. Errors here are certified only after inner-script
validation. Missing formal arguments have the value undefined.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

structure Activation where
  code : Code
  returns : Bool
  ctx : Fresh.Context
  receiver : ObjectId
  args : List Fresh.V
  deriving Repr

def Activation.access (s : Activation) := s.code.access s.returns

def Activation.enabled (s : Activation) : Prop :=
  s.code.instantiate s.ctx.env false = .execute false ∧ s.code.target = .receiver

instance (s : Activation) : Decidable s.enabled := by
  unfold Activation.enabled
  infer_instance

def Activation.eval (s : Activation) (w : Fresh.World) :
    Option (Fresh.Answer Fresh.V) :=
  if s.enabled then s.access.invoke s.ctx s.receiver s.args w else none

def Activation.Ran (s : Activation) (w : Fresh.World) (result : Fresh.Answer Fresh.V) : Prop :=
  s.enabled ∧ (∃ b, PrivateScope.Resolves s.code.label s.ctx.env b) ∧
  Fresh.Executed s.access s.ctx s.receiver s.args w result

theorem Activation.ran {s : Activation} {w out} (ok : s.eval w = some out) : s.Ran w out := by
  rw [eval] at ok
  split at ok
  · rename_i allowed
    exact ⟨allowed,(Code.entered allowed.1).1,Fresh.executed ok⟩
  · cases ok

def Activation.wrongBrand (s : Activation) (w : Fresh.World) : Option Unit := do
  let r ← s.access.prepare s.ctx s.receiver s.args
  if s.enabled ∧ r.address.owner = s.ctx.owner ∧ findSlot w.heap r.address = none then some () else none

def Activation.Failed (s : Activation) (w : Fresh.World) : Prop :=
  s.Ran w (.typeError,w) ∧ s.eval w = some (.typeError,w) ∧
  ∃ r, Fresh.Prepared s.access s.ctx s.receiver s.args r ∧
    r.address.receiver = s.receiver ∧ r.address.owner = s.ctx.owner ∧
    findSlot w.heap r.address = none

theorem Activation.failed {s : Activation} {w} (ok : s.wrongBrand w = some ()) : s.Failed w := by
  rw [wrongBrand] at ok
  obtain ⟨r,ready,ok⟩ := splitBind ok
  change (if s.enabled ∧ r.address.owner = s.ctx.owner ∧ findSlot w.heap r.address = none then some () else none) =
    some () at ok
  split at ok
  · rename_i yes
    have called : s.eval w = some (.typeError,w) := by
      rw [eval,ite_eq_left yes.1]
      exact Fresh.brand_error ready yes.2.2
    have proof := Fresh.prepared ready
    obtain ⟨_,_,_,_,base,_⟩ := proof
    exact ⟨ran called,called,r,Fresh.prepared ready,(Option.some.inj base).symm,yes.2⟩
  · cases ok

def asDatum : Fresh.V → Option Datum
  | .primitive d => some d
  | _ => none

def observe (w : Fresh.World) (id : ObjectId) (returned : Fresh.V) : Option String → Option Datum
  | none => asDatum returned
  | some key => do asDatum (← Fresh.getValue w id key)

theorem read_back {w id v key d} (ok : observe w id v (some key) = some d) :
    Fresh.getValue w id key = some (.primitive d) := by
  rw [observe] at ok
  obtain ⟨value,found,ok⟩ := splitBind ok
  cases value with
  | primitive _ => cases ok; exact found
  | _ => cases ok

def checkValue (s : Activation) (w : Fresh.World) (field : Option String) :
    Option (Datum × Fresh.World) := do
  let (.normal v,next) ← s.eval w | none
  let value ← observe next s.receiver v field
  return (value,next)

def Checked (s : Activation) (w : Fresh.World) (field : Option String)
    (value : Datum) (next : Fresh.World) : Prop :=
  ∃ returned, s.Ran w (.normal returned,next) ∧ observe next s.receiver returned field = some value

theorem checked {s w field value next} (ok : checkValue s w field = some (value,next)) :
    Checked s w field value next := by
  rw [checkValue] at ok
  obtain ⟨⟨status,after⟩,ran,ok⟩ := splitBind ok
  cases status with
  | normal v =>
    obtain ⟨d,observed,ok⟩ := splitBind ok
    cases ok
    exact ⟨v,Activation.ran ran,observed⟩
  | _ => cases ok

theorem Checked.field {s w key value next}
    (ok : Checked s w (some key) value next) :
    Fresh.getValue next s.receiver key = some (.primitive value) := by
  obtain ⟨_,_,observed⟩ := ok
  exact read_back observed

def arguments (params : List String) (args : List Datum) : List Fresh.V :=
  match params,args with
  | _::_,[] => [.undef]
  | _,_ => args.map Objects.Value.primitive

theorem omitted (arg : String) : arguments [arg] [] = [.undef] := rfl
end JsProof.Test262.Classes.PrivateEval
