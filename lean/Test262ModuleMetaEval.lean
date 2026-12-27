import Test262ModuleMetaWorld
import Test262ModuleMetaScript

/-!
Left-to-right observations thread the same store through both expressions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open ModuleLive

open Values

def eval (s : World) (owner : String) : Term → Result
  | .current | .immediate => some (current s owner)
  | .literal d => some (.primitive d,s)
  | .variable x => do return (← read s owner x,s)
  | .call name => call s owner name
  | .kind => inspectCurrent s owner fun _ =>
      some (.primitive (.text ((bytes "object").map Char.toNat)))
  | .inspect op => inspectCurrent s owner fun obj => some (inspect obj op)
  | .property k => inspectCurrent s owner fun obj => readData obj k
  | .descriptor k => inspectCurrent s owner fun obj =>
      if (obj.own (.string k)).isNone then some .undef else none
  | .remove k => do
    let t ← edit s owner (remove · k)
    return (.primitive (.flag true),t)

def mutate (s : World) (owner : String) : Change → Option World
  | .put key v => edit s owner (putData · key v)
  | .prevent => edit s owner fun o => some {o with extensible := false}
  | .seal => edit s owner fun o => some (Objects.Integrity.protect .sealed o)
  | .freeze => edit s owner fun o => some (Objects.Integrity.protect .frozen o)
  | .setPrototype name => do
    let (id,state) := ensure s.objects owner
    let proto ← match name with
      | none => some none
      | some x => do
        let .object oid ← read s owner x | none
        some (some oid)
    let (.normal true,h) ← Objects.Prototypes.set state.heap id proto | none
    return {s with objects := {state with heap := h}}

-- Require a specific Script violation before reporting a syntax error.
-- A dynamic import or an unsupported argument cannot satisfy the test.
def attempt (s : World) (owner : String) : Attempt → Option (Runtime.Error × World)
  | .call | .construct => some (.typeError,(current s owner).2)
  | .runEval direct code =>
    if rejectsScript direct code then some (.syntaxError,s) else none

theorem eval_error {s t owner direct code err}
    (ok : attempt s owner (.runEval direct code) = some (err,t)) :
    ScriptError direct code ∧ err = .syntaxError ∧ t = s := by
  rw [attempt] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rejectsScript_sound h,rfl,rfl⟩
  · cases ok

def test (s : World) (owner : String) : Test → Option (Bool × World)
  | .equal positive lhs rhs => do
    let (a,t) ← eval s owner lhs
    let (b,u) ← eval t owner rhs
    return (decide (same a b = positive),u)
  | .throws expected op => do
    let (raised,t) ← attempt s owner op
    some (decide (raised = expected),t)

def perform (owner : String) (s : World) : Effect → Option World
  | .assign x rhs => do
    let key : Location := ⟨owner,x⟩
    let some (.direct true (some (.scalar .undef))) := slot key s.locals | none
    let (v,t) ← match rhs with
      | some expr => eval s owner expr
      | none =>
        let (id,h) := s.objects.heap.allocate { prototype := some 0 }
        some (.object id,{s with objects := {s.objects with heap := h}})
    return {t with assigned := (key,v)::t.assigned}
  | .mutate update => mutate s owner update
  | .observe check => do
    let (true,t) ← test s owner check | none
    return {t with checks := t.checks+1}
  | .evaluate t => do return (← eval s owner t).2

def step (_ : Modules.Table) (owner : String) (s : World) : Action → Option World
  | .link _ => some s
  | .function name ret => some {s with functions := (⟨owner,name⟩,ret)::s.functions}
  | .perform e => perform owner s e
  | .whenExtensible body => do
    let (.primitive (.flag b),t) ← eval s owner (.inspect .extensible) | none
    if b then body.foldlM (perform owner) t else some t

def model : ModuleEffects.Model Program Action World :=
  ⟨Program.project,Program.code,fun locals => {locals},step⟩

end JsProof.Test262.ModuleMeta
