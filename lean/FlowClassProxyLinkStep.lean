import FlowClassProxyLinkExpr

/-! Check the completion kind before comparing values. The expected
    expression sees all trap effects from the actual expression.
    Append the observation after all trap and getter events. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def success (e : Expr) : Code (V × Log) :=
  (expression e).bind fun
    | (.normal v,events) => .done (v,events)
    | _ => .blocked "unexpected throw"

def caught (e : Expr) : Code (Error × Log) :=
  (expression e).bind fun
    | (.abrupt reason,events) => .done (reason,events)
    | _ => .blocked "expected throw"

def reorder {A : Type} (r : A × Log × World) : (A × Log) × World := ((r.1,r.2.1),r.2.2)

theorem success_effect (e s) :
    Flow.Linear.effect (success e) s = (normal s e).map reorder := by
  have run := expr_effect e s
  rw [Same] at run
  rw [success,sequence,run,normal]
  cases evaluate s e with
  | none => rfl
  | some r => rcases r with ⟨_|_,_,_⟩ <;> rfl

theorem caught_effect (e s) :
    Flow.Linear.effect (caught e) s = (raised s e).map reorder := by
  have run := expr_effect e s
  rw [Same] at run
  rw [caught,sequence,run,raised]
  cases evaluate s e with
  | none => rfl
  | some r => rcases r with ⟨_|_,_,_⟩ <;> rfl

def command : Command → Code Log
  | .reserve names => (reserve names).bind fun _ => .done []
  | .function x => (function x).bind fun _ => .done []
  | .save decl x e => (success e).bind fun a =>
    (assign decl x a.1).bind fun _ => .done a.2
  | .run e => (success e).bind fun a => .done a.2
  | .same e rhs => (success e).bind fun a =>
    (term [] rhs).bind fun v =>
    insist (decide (a.1 = v)) (.done (a.2 ++ [.same a.1]))
  | .truth neg e => (success e).bind fun a =>
    insist (passes neg a.1) (.done (a.2 ++ [.truth neg]))
  | .raises expected e => (caught e).bind fun a =>
    insist (decide (a.1.kind = expected)) (.done (a.2 ++ [.caught a.1]))

theorem stepped (cmd s) : Flow.Linear.effect (command cmd) s = step s cmd := by
  cases cmd with
  | reserve names =>
    rw [command,sequence,reserved,step]
    cases s.reserve names <;> rfl
  | function x =>
    rw [command,sequence,defined,step]
    cases s.defineFunction x <;> rfl
  | save decl x e =>
    rw [command,sequence,success_effect,step]
    cases normal s e with
    | none => rfl
    | some r =>
      rcases r with ⟨v,es,t⟩
      dsimp only [reorder,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,assigned]
      cases put t decl x v <;> rfl
  | run e =>
    rw [command,sequence,success_effect,step]
    cases normal s e <;> rfl
  | same e rhs =>
    rw [command,sequence,success_effect,step]
    cases normal s e with
    | none => rfl
    | some r =>
      rcases r with ⟨v,es,t⟩
      dsimp only [reorder,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,term_effect]
      cases t.term [] rhs with
      | none => rfl
      | some p =>
        rcases p with ⟨w,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (v = w) <;> rfl
  | truth neg e =>
    rw [command,sequence,success_effect,step]
    cases normal s e with
    | none => rfl
    | some r =>
      rcases r with ⟨v,es,t⟩
      dsimp only [reorder,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases passes neg v <;> rfl
  | raises expected e =>
    rw [command,sequence,caught_effect,step]
    cases raised s e with
    | none => rfl
    | some r =>
      rcases r with ⟨reason,es,t⟩
      dsimp only [reorder,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases decide (reason.kind = expected) <;> rfl

end JsProof.Test262.ProxyPrototype.LinkFlow
