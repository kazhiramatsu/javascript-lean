import FlowClassHomeCall
import Test262ComputedHomeCall

/-! Child bodies issue real super calls. A missing child interpretation
    uses the profile's unsupported-state fallback. This rule is separate
    from the call and from checking the resulting trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedHome.HomeFlow
open Values (Text Number Datum)
open Objects (ObjectId Key Object)
open Flow (Runs)
open Flow.Linear (machine expansion effect runs_iff effect_of_implements)
open Flow.Effect (Implements)
open ComputedAccess (fold Steps)

variable {h t : Store}

def setterReply : Reply → Command Reply
  | .normal .undef => .done (.normal .undef)
  | _ => .blocked "unexpected parent setter result"

def readReply (first : Text) : Reply → Command Reply
  | .normal (.primitive (.text suffix)) => .done (.normal (text (first ++ suffix)))
  | _ => .blocked "missing parent string"

def childBody (self : V) (home : ObjectId) (first : Text) :
    Form → Option Nat → List V → Command Reply
  | .setter,some n,[v] =>
    if v = number n then (superCall home self first (some n)).bind setterReply
    else .blocked "mismatched setter value"
  | .getter,none,[] | .method,none,[] =>
    (superCall home self first none).bind (readReply first)
  | _,_,_ => .blocked "unsupported arguments"

theorem child_effect (s self home first form rhs passed) :
    effect (childBody self home first form rhs passed) s =
    child s self home form first rhs passed := by
  cases form <;> cases rhs <;> cases passed <;> try rfl
  case setter.some.cons n v vs =>
    cases vs with
    | cons => rfl
    | nil =>
      unfold child
      rw [childBody]
      by_cases agree : v = number n
      · rw [ite_eq_left agree,Flow.Linear.sequence,effect_of_implements (dispatch_iff ..)]
        dsimp only
        simp only [agree,guard,↓reduceIte,Option.bind_eq_bind]
        cases dispatch s home self first (some n) with
        | none => rfl
        | some reply =>
          rcases reply with ⟨⟨d|_|_⟩|_|_,_⟩ <;> try rfl
          cases d <;> rfl
      · rw [ite_eq_right agree]
        simp only [guard,ite_eq_right agree]
        rfl
  all_goals
    unfold child
    rw [childBody,Flow.Linear.sequence,effect_of_implements (dispatch_iff ..)]
    dsimp only
    cases dispatch s home self first none with
    | none => rfl
    | some reply =>
      rcases reply with ⟨⟨d|_|_⟩|_|_,_⟩ <;> try rfl
      cases d <;> rfl

def fire (rhs : Option Nat) : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun id self passed => .read fun s =>
  match Classes.lookup id s.extra.code with
  | some (.entry home form first) =>
      Flow.Linear.onBlocked (childBody self home first form rhs passed) invalidCall
  | _ => invalidCall

theorem dispatches (rhs) :
    Flow.OrdinaryAccess.Dispatches machine (fire rhs) (invokeBody rhs) := by
  intro id self passed s out u
  rw [runs_iff]
  dsimp only [fire,invokeBody]
  rw [effect]
  cases Classes.lookup id s.extra.code with
  | none => rfl
  | some code =>
    cases code with
    | parent => rfl
    | entry home form first =>
      dsimp only [Flow.Linear.onBlocked]
      rw [effect,Flow.Linear.resume_effect,child_effect]
      cases child s self home form first rhs passed <;> rfl

end JsProof.Test262.ComputedHome.HomeFlow
