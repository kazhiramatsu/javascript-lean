import FlowLexicalDynamicCall

/-!
Install a non-deletable global and assign it in a separate step.
An eval alias is read from the intrinsic binding, installed, then
looked up and tested for intrinsic identity before the indirect call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}
open LexicalDynamic (Body Answer early)
variable {b : LexicalDynamic.Body} {out : LexicalDynamic.Answer}
open LexicalDynamic (Generated callable)
open ReturnFlowComposition (invoke invoke_eq)
variable {fn : Generated} {answer : Except V V}
open LexicalDynamic (Mode Observation family required allowed)
variable {p : LexicalDynamic.Program} {r : Observation} {mode : Mode}


def install (name : String) (v : V) : Code Object Unit :=
  (declare (key name) false).bind fun _ => EvalObject.put (key name) v

theorem install_eq (name : String) (v : V) :
    store (install name v) freshRealm = LexicalDynamic.install name v := by
  rw [install,store_then,declare_eq,LexicalDynamic.install]
  exact continue_eq (EvalObject.put_eq _ _)

def verifyAlias (name : String) : Code Object Unit :=
  (EvalObject.value (key name)).bind fun f =>
    if f = intrinsic then .done () else .blocked "nonintrinsic eval alias"

theorem verify_eq (name : String) (g : Object) :
    store (verifyAlias name) g = (do
      let some (.data f _ _ _) := g.own (key name) | none
      guard (f = intrinsic)
      pure g : Option Object) := by
  rw [verifyAlias,store_bind,EvalObject.value,effect]
  cases g.own (key name) with
  | none => rfl
  | some desc =>
    cases desc with
    | accessor => rfl
    | data value =>
      dsimp only [effect,Bind.bind,Option.bind]
      by_cases h : value = intrinsic
      · cases h; rfl
      · rw [ite_eq_right h]; simp only [guard,h]; rfl

def alias (name : String) : Code Object Unit :=
  (EvalObject.value (key "eval")).bind fun f =>
    (install name f).bind fun _ => verifyAlias name

theorem alias_eq (name : String) :
    store (alias name) freshRealm = LexicalDynamic.alias name := by
  have read : effect (EvalObject.value (key "eval")) freshRealm = some (intrinsic,freshRealm) := rfl
  rw [alias,store_continue read]
  rw [store_then,install_eq]
  change (_ >>= _) = (LexicalDynamic.install name intrinsic >>= _)
  exact continue_eq (verify_eq name)

def setup (code : Code Object Unit) : Code Frame Unit := global.lift id code

def realm : Frame := ⟨freshRealm,none⟩

theorem setup_eq (code : Code Object Unit) :
    store (setup code) realm = (store code freshRealm).map (fun g => ⟨g,none⟩) :=
  lift_store global code realm

end JsProof.Test262.LexicalDynamicComposition
