import FlowLocaleInvoke
import FlowLinearOptional
import FlowLinearGuard
import FlowClassLinearFallback
import Test262ObjectLocale

/-! Resolve the user body on the current heap. Record the incoming
receiver before capturing the result of typeof in the getter closure.
Only an unsupported user operation rolls back to the invalid state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}

abbrev Reply := Code World (Objects.Completion V)
abbrev Exec {A : Type} (x : Code World A) (h : World) (a : A) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start x h) (Flow.VM.start (.done a) t)

def bindReceiver (v : V) : Code World V := .read fun h =>
  if h.extra.strict then .done v
  else if v = .undef ∨ v = .primitive .null then .done (.object globalId)
  else (Flow.PrototypeGraph.coerce realm v).bind fun
    | .normal i => .done (.object i)
    | _ => .blocked "receiver boxing"

theorem bind_eq (v h) : effect (bindReceiver v) h = bindThis h v := by
  rw [bindReceiver,effect,bindThis]
  cases h.extra.strict with
  | true => rfl
  | false =>
    by_cases nil : v = .undef ∨ v = .primitive .null
    · rw [ite_eq_left nil,ite_eq_left nil]; rfl
    · rw [ite_eq_right nil,ite_eq_right nil]
      rw [ite_eq_right (Bool.false_ne_true),sequence,Flow.PrototypeGraph.coerce_effect]
      apply continue_eq
      rintro ⟨r,t⟩
      cases r <;> rfl

def finishBody (bound : V) : Body → Reply
  | .method => .read fun h => .done (.normal (typeof h bound))
  | .getter x => .read fun h =>
    let value := typeof h bound
    let (fn,t) := closure h (.captured x value)
    .write (record t (.capture x value fn)) (.done (.normal (.object fn)))
  | .captured _ result => .done (.normal result)
  | .trial s => .done (.normal (.primitive (.text s)))

def user (i : Nat) (v : V) (args : List V) : Reply :=
  require args.isEmpty <| .read fun h => fetch (body h i) fun b =>
    (bindReceiver v).bind fun bound => .read fun t =>
      .write (record t (.entered i v bound)) (finishBody bound b)

theorem user_eq (i v args h) : effect (user i v args) h = userCall h i v args := by
  rw [user,require_eq,userCall]
  apply continue_eq
  intro _
  rw [effect]
  apply lookup_eq
  intro b
  rw [sequence,bind_eq]
  apply continue_eq
  rintro ⟨bound,t⟩
  cases b <;> rfl

def invalidate : Reply := .read fun h =>
  .write {h with extra := {h.extra with invalid := true}} (.done (.throwValue .undef))

def fire : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun i v args => Flow.Linear.onBlocked (user i v args) invalidate

theorem fire_eq (i v args h) : effect (fire i v args) h = some (call i v args h) := by
  rw [fire,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,user_eq,call]
  cases userCall h i v args <;> rfl

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire call := by
  intro i v args h out t
  rw [Flow.Linear.runs_iff,fire_eq]

end JsProof.Test262.ObjectLocaleComposition
