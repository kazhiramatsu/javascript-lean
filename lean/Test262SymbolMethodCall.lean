import Test262SymbolData

/-! A symbolic call on a fresh symbol, registry entry or well-known
token agrees with the concrete ThisSymbolValue computation. Slotless
objects can be projected to one anonymous object for this operation
because neither object equality nor any property is inspected here. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolMethod
open Objects SymbolPrototype
open Symbols (Pool Token)
open SymbolRegistryScript (State V Output Fault)

def brand : V → Option Token
  | .token t | .wrapped t => some t
  | _ => none

def success (s : State) (m : Member) (t : Token) : Output :=
  match m with
  | .valueOf | .toPrimitive => (.ok (.token t),s)
  | .description => (.ok (.text t.description),s.record (.description t t.description))
  | .toString => (.ok (.primitive (.text (descriptive t.description))),
      s.record (.description t t.description))

def invoke (s : State) (m : Member) (v : V) : Option Output :=
  match brand v with
  | none => some (.error .typeError,s)
  | some t => if t.known s.history then some (success s m t) else none

def receiver (pool : Pool) : V → Option (SymbolPrototype.World × Objects.Value)
  | .primitive v => some (initial,.primitive v)
  | .token t => (t.resolve pool).map fun i => (withBox i,.symbol i)
  | .wrapped t => (t.resolve pool).map fun i => (withBox i,.object wrapperId)
  | .fn i => some (initial,.object i)
  | _ => some (⟨initial.nodes ++ [{}],[]⟩,.object wrapperId)

def observe (pool : Pool) : Except Fault V → Option (Objects.Completion Objects.Value)
  | .error .typeError => some .typeError
  | .ok (.primitive v) => some (.normal (.primitive v))
  | .ok (.token t) => (t.resolve pool).map fun i => .normal (.symbol i)
  | _ => none

theorem returns (s : State) (m : Member) {t : Token} (hit : t.resolve pool = some i) :
    observe pool (success s m t).1 = some (.normal (response pool i m)) := by
  cases m with
  | toPrimitive | valueOf =>
    change (t.resolve pool).map (fun j => Objects.Completion.normal (Objects.Value.symbol j)) = _
    rw [hit];rfl
  | description =>
    rw [response,Symbols.resolved_description hit]
    change observe pool (.ok (.text t.description)) = _
    cases t.description <;> rfl
  | toString => rw [response,Symbols.resolved_description hit];rfl

def Realized (pool : Pool) (v : V) (m : Member) (out : Output) :=
  ∃ h x, receiver pool v = some (h,x) ∧
    ∀ args, observe pool out.1 = some (SymbolPrototype.call pool h m x args)

theorem invoke_sound (s : State) (m : Member) (v : V) {out : Output}
    (ok : invoke s m v = some out) (prior : Pool) :
    Realized (Symbols.replay prior s.history) v m out := by
  cases v with
  | token t | wrapped t =>
    change (if t.known s.history then some (success s m t) else none) = some out at ok
    split at ok
    next known =>
      cases ok
      obtain ⟨i,hit⟩ := Symbols.token_available prior known
      unfold Realized
      rw [receiver,hit]
      exact ⟨_,_,rfl,fun _ => returns s m hit⟩
    next => cases ok
  | _ => cases ok;exact ⟨_,_,rfl,fun _ => rfl⟩

theorem wrong_brand (s : State) (m : Member) (bad : brand v = none) :
    invoke s m v = some (.error .typeError,s) := by rw [invoke,bad]

theorem same_receiver (s : State) (m : Member) (t : Token) :
    invoke s m (.wrapped t) = invoke s m (.token t) := rfl

theorem ignores_hint (s : State) (v : V) :
    invoke s .toPrimitive v = invoke s .valueOf v := rfl

end JsProof.Test262.SymbolMethod
