import JModelYieldLiteralFields
import FlowClassRegExpContextCall

/-!
The ordinary RegExp path checks identity and original flags, performs both method lookups inside the shared RegExp plan and changes only the heap of the suspended activation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralClient
open Test262 Objects
open GeneratorMeta (V key flag)
open YieldLiteral (Memory Form)
open Flow (Runs)
open Flow.Linear (Code machine effect)
open Test262.RegExpContext (Literal Invoked)
open Test262.RegExpContext.ContextFlow (run_effect run_iff)
open Flow.Linear (projection lift_eq sequence)

def heap : Flow.Linear.Projection StringScripts.World Memory :=
  projection (fun m => m.realm.heap) (fun m h => {m with realm := {m.realm with heap := h}})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def answer : Objects.Completion RegExpCore.AnswerId → Code Memory V
  | .normal a => .done (flag a.isSome)
  | _ => .blocked "abrupt RegExp.test"

def test (i : ObjectId) (rx : Literal) (subject : Values.Text) : Code Memory V :=
  .read fun m =>
    if m.pattern = some i then
      if StringFlags.original m.realm.scope i = some rx.flags then
        (heap.lift id (Test262.RegExpContext.ContextFlow.run rx.rule i .test (.text subject))).bind answer
      else .blocked "original flags"
    else .blocked "RegExp receiver"

theorem test_eq (m : Memory) (i : ObjectId) (rx : Literal) (subject : Values.Text) :
    effect (test i rx subject) m = YieldLiteral.test m i rx subject := by
  rw [test,effect,YieldLiteral.test]
  by_cases receiver : m.pattern = some i
  · rw [ite_eq_left receiver,decide_eq_true receiver]
    by_cases flagOK : StringFlags.original m.realm.scope i = some rx.flags
    · rw [ite_eq_left flagOK,decide_eq_true flagOK,sequence,lift_eq,run_effect]
      dsimp only [heap,projection,guard,decide_true,ite_true,Option.bind_eq_bind,Option.bind,pure]
      cases Test262.RegExpContext.invoke rx.rule i .test (.text subject) m.realm.heap with
      | none => rfl
      | some pair =>
        obtain ⟨r,_⟩ := pair
        cases r <;> rfl
    · rw [ite_eq_right flagOK,decide_eq_false flagOK]
      rfl
  · rw [ite_eq_right receiver,decide_eq_false receiver]
    rfl

def examine (form : Form) (v : V) : Code Memory V :=
  match form,v with
  | .template ..,_ => .done v
  | .regexp rx subject,.object i => test i rx subject
  | _,_ => .blocked "non-object pattern"

theorem examine_eq (m : Memory) (form : Form) (v : V) :
    effect (examine form v) m = YieldLiteral.examine form m v := by
  cases form with
  | template => rfl
  | regexp =>
    cases v with
    | object => exact test_eq _ _ _ _
    | _ => rfl

variable {m t : Memory} {form : Form} {v y : V}

def Preserved (m t : Memory) :=
  t.realm.scope = m.realm.scope ∧ t.pattern = m.pattern ∧
    t.iterator = m.iterator ∧ t.nextFn = m.nextFn

theorem preserved (ok : Runs machine (examine form v) m y t) : Preserved m t := by
  rw [Flow.Linear.runs_iff,examine_eq] at ok
  cases form with
  | template =>
    cases ok
    exact ⟨rfl,rfl,rfl,rfl⟩
  | regexp =>
    cases v with
    | object =>
      obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
      obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
      obtain ⟨⟨out,_⟩,_,ok⟩ := GeneratorMeta.unpack ok
      cases out <;> cases ok
      exact ⟨rfl,rfl,rfl,rfl⟩
    | _ => cases ok

end JsProof.JSCert.Registered.LiteralClient
