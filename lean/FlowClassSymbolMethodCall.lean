import FlowClassSymbolMethodReceiver

/-! An accepted symbolic method answer must agree with an actual VM
    call on the represented receiver for any supplied registry history. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.SymbolMethod.MethodFlow
open SymbolPrototype
open SymbolRegistryScript (State V Output Fault)
open SymbolRegistryScript.RegistryFlow (Code expr expr_effect)
open Symbols (Pool Token)
open Flow.Linear (effect sequence fetch insist machine isolate effect_of_implements)
open Flow.Linear.Commands (receipt)

abbrev Reply := Except Fault V

def successCode (m : Member) (t : Token) : Code Reply :=
  match m with
  | .valueOf | .toPrimitive => .done (.ok (.token t))
  | .description =>
    SymbolRegistryScript.RegistryFlow.record (.description t t.description) (.text t.description)
  | .toString =>
    SymbolRegistryScript.RegistryFlow.record (.description t t.description)
      (.primitive (.text (descriptive t.description)))

theorem success_effect (m t s) : effect (successCode m t) s = some (success s m t) := by
  cases m <;> rfl

def symbolic (m : Member) (x : V) : Code Reply :=
  .read fun s => match brand x with
  | none => .done (.error .typeError)
  | some t => insist (t.known s.history) (successCode m t)

theorem symbolic_effect (m x s) : effect (symbolic m x) s = invoke s m x := by
  rw [symbolic,effect,invoke]
  cases brand x with
  | none => rfl
  | some t =>
    dsimp only
    cases t.known s.history with
    | false => rfl
    | true => exact success_effect ..

def concrete (direct : Bool) (pool : Pool) (m : Member) (x : Objects.Value) : Internal Answer :=
  if direct then inheritedCall pool m x else call pool m x

theorem concrete_effect {direct : Bool} {pool : Pool} {v : V} {h x}
    (allowed : direct = true → (brand v).isSome = true)
    (selected : receiver pool v = some (h,x)) (m args) :
    effect (concrete direct pool m x) h = some (SymbolPrototype.call pool h m x args,h) := by
  cases direct with
  | false => exact call_effect ..
  | true =>
    have known := allowed rfl
    cases v with
    | token a | wrapped a =>
      rw [receiver] at selected
      cases hit : a.resolve pool with
      | none => rw [hit] at selected; cases selected
      | some i =>
        rw [hit] at selected
        cases selected
        exact inherited_effect ..
    | _ => cases known

def attempt (prior : Pool) (direct : Bool) (m : Member) (v : V) : Code Reply :=
  .read fun s =>
    let pool := Symbols.replay prior s.history
    fetch (receiver pool v) fun hx =>
    (isolate hx.1 (concrete direct pool m hx.2)).bind fun actual =>
    (symbolic m v).bind fun answer =>
    insist (decide (observe pool answer = some actual.1)) (.done answer)

theorem attempt_effect (prior : Pool) (direct : Bool) (m v s)
    (allowed : direct = true → (brand v).isSome = true) :
    effect (attempt prior direct m v) s = invoke s m v := by
  rw [attempt,effect]
  dsimp only
  cases eq : invoke s m v with
  | some answer =>
    obtain ⟨h,x,selected,ok⟩ := invoke_sound s m v eq prior
    rw [selected]
    dsimp only [fetch]
    rw [sequence,Flow.Linear.isolate_eq,concrete_effect allowed selected m []]
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,symbolic_effect,eq]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [insist,ite_eq_left (decide_eq_true (ok []))]
    rfl
  | none =>
    cases selected : receiver (Symbols.replay prior s.history) v with
    | none => rfl
    | some p =>
      obtain ⟨h,x⟩ := p
      dsimp only [fetch]
      rw [sequence,Flow.Linear.isolate_eq,concrete_effect allowed selected m []]
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,symbolic_effect,eq]
      rfl

end JsProof.Test262.SymbolMethod.MethodFlow
