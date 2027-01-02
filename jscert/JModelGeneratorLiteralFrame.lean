import JModelAsyncMachine
import Test262LiteralMethodInvoke

/-!
A function call reads its own registry entry, binds the receiver and
initializes the parameter list in the current store. A default expression
may update the captured names and record its phase before any suspension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open Objects (ObjectId)
open AsyncActivation (Receiver bindThis)

abbrev Task := Code Store

def parameters (c : Closure Body) (args : List V) : Task (List V) :=
  let first := args.head?.getD .undef
  match c.body with
  | .reference =>
    if first = .undef then
      .read fun h => fetch (read h "await") fun v =>
        .write (save h "fromParam" v) (emit fun t => ([v],record t .parameter))
    else .done [first]
  | .identity usesDefault =>
    if usesDefault ∧ first = .undef then .read fun h => fetch (read h "yield") fun v => .done [v]
    else .done [first]
  | _ => .done args

theorem initialized (h : Store) (c : Closure Body) (args : List V) :
    effect (parameters c args) h = init h c args := by
  rw [parameters,init]
  cases c.body with
  | reference =>
    dsimp only
    split
    · rw [effect,Flow.Linear.lookup]
      cases read h "await" <;> rfl
    · rfl
  | identity =>
    dsimp only
    split
    · rw [effect,Flow.Linear.lookup]
      cases read h "yield" <;> rfl
    · rfl
  | _ => rfl

def frame (id : ObjectId) (recv : Receiver) (args : List V) : Task LiteralMethod.Frame :=
  .read fun h => fetch (retrieve id h.extra.methods) fun c =>
    let self := bindThis globalId c.strict recv
    (parameters c args).bind fun vs => .done ⟨id,c,self,vs⟩

theorem frame_eq (h : Store) (id : ObjectId) (recv : Receiver) (args : List V) :
    effect (frame id recv args) h = LiteralMethod.enter h id recv args := by
  rw [frame,effect,Flow.Linear.lookup,LiteralMethod.enter]
  cases retrieve id h.extra.methods with
  | none => rfl
  | some c =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,initialized]
    cases init h c args with
    | none => rfl
    | some pair => cases pair; rfl

theorem entered {h t : Store} {id : ObjectId} {recv : Receiver} {args : List V} {f : LiteralMethod.Frame} :
    Ends (frame id recv args) h f t ↔ Entered h id recv args f t := by
  rw [relation,runs_iff,frame_eq,enter_iff]

end JsProof.JSCert.Registered.LiteralPlan
