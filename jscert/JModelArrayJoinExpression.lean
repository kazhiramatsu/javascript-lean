import JModelArrayJoinCall

/-! The method identity is checked on both prototype queries and
calls. Each operand of a comparison observes the actual effects of
the preceding one, including invoked getters and user methods. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayJoinVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next chain)
open Test262.JoinScripts (Realm V Printer Render Method)
open Test262.JoinScripts.JoinFlow (Code ResultCode)
open Values (Text)
variable {h t u : Realm} {i : ObjectId}

open Test262.JoinScripts (Input Call Request)
open Test262.SearchEffects.HookFlow (load load_effect list_effect)
open Test262.RangeScripts.RangeFlow (value value_effect)
open Flow.Linear.Commands (receipt)

theorem order {c : Call} {out}
    (run : Runs machine (call c) h out t) :
    ∃ i holder acquired x before args ready,
      Runs machine (input c.holder) h (.object i) holder ∧
      Runs machine (load i c.method.key) holder (.normal (.object c.method.slot)) acquired ∧
      Runs machine (receiver i c) acquired x before ∧
      Runs machine (Flow.Events.compile input c.args) before args ready ∧
      Runs machine (builtin x args c.method) ready out t := by
  rw [call,Runs.bind_iff] at run
  obtain ⟨r,ready,pre,last⟩ := run
  rw [request,Runs.bind_iff] at pre
  obtain ⟨v,holder,first,rest⟩ := pre
  cases v with
  | object i =>
    obtain ⟨tag,acquired,read,rest⟩ := Runs.bind_iff.mp rest
    rcases tag with (_|fn|_)|_|_ <;> try exact (by cases rest)
    rw [Flow.Linear.require_iff] at rest
    obtain ⟨eq,rest⟩ := rest
    subst fn
    obtain ⟨x,before,recv,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨args,_,arg,done⟩ := Runs.bind_iff.mp tail
    cases done
    exact ⟨_,_,_,_,_,_,_,first,read,recv,arg,last⟩
  | _ => cases rest

def result (c : Call) : Code V :=
  (call c).bind fun
    | .normal v => .done v
    | _ => .blocked "unexpected join exception"

theorem result_effect (c h) : effect (result c) h = JoinScripts.normal h c := by
  rw [result,JoinScripts.normal]
  apply receiving (call_effect c h)
  intro tag _
  cases tag <;> rfl

def expr : JoinScripts.Expr → Code V
  | .input arg => input arg
  | .invoke c => result c
  | .prototype m => (value ArrayScripts.arrayProto m.key).bind fun
    | .object i =>
      Flow.Linear.require (i = m.slot) (value i ConcatScripts.prototypeKey)
    | _ => .blocked "expected an intrinsic method"

theorem expr_effect (e h) : effect (expr e) h = JoinScripts.Expr.eval h e := by
  cases e with
  | input arg => exact input_effect arg h
  | invoke c => exact result_effect c h
  | prototype m =>
    rw [expr,JoinScripts.Expr.eval]
    apply receiving (value_effect ArrayScripts.arrayProto m.key h)
    intro out t
    cases out with
    | object id =>
      dsimp only
      rw [Flow.Linear.require_eq,value_effect]
    | _ => rfl

def compare (a b : JoinScripts.Expr) (pred : V → V → Bool) : Code Unit :=
  (expr a).bind fun x => (expr b).bind fun y => Flow.Linear.insist (pred x y) (.done ())

theorem comparison (a b pred h) :
    effect (compare a b pred) h = (JoinScripts.compare h a b pred).map receipt := by
  rw [compare,JoinScripts.compare]
  apply Flow.Linear.Gate.value (expr_effect a h)
  intro x t
  apply Flow.Linear.Gate.value (expr_effect b t)
  intro y u
  dsimp only
  cases pred x y <;> rfl

end JsProof.JSCert.Registered.ArrayJoinVM
