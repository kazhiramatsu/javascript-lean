import Test262StringProtocolOverrideBody

/-! The first expression obtains the hook from the supplied object.
Both editions dispatch the same calls for object patterns. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)

def ops (s : Site) : Protocol.Ops State where
  strings := { RegExpSteps.ops.strings with
    conversion := ⟨StringScripts.lookup,fun _ f => decide (f = .object s.id),call s⟩ }
  symbol := StringEdition.symbol
  primitiveGet h v k := do
    let i ← StringScripts.wrapperPrototype v
    Objects.get getter h i k v 3

def input (k : RegExpProtocol.Kind) (x : Action) (v : Objects.Value) : Protocol.Input :=
  ⟨protocol k,text x.subject,v,x.extra⟩

def send (k : RegExpProtocol.Kind) (s : Site) (a : Action) (h : World) :
    Option (Objects.Value × World) := do
  let (.normal (some v),t) ← Protocol.run .es2025 (ops s) (input k a (.object s.receiver)) h
    | none
  return (v,t)

def Sent (k : RegExpProtocol.Kind) (s : Site) (a : Action) (h : World)
    (v : Objects.Value) (t : World) :=
  ∀ edition, Protocol.Executed edition (ops s) (input k a (.object s.receiver))
    h (.normal (some v),t)

theorem sent (ok : send k s a h = some (v,t)) : Sent k s a h v t := by
  obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next _ _ eq =>
    cases eq
    cases tail
    intro edition
    apply Protocol.run_iff.mp
    cases edition with
    | es2025 => exact hit
    | tc39_3009 =>
      rw [← Protocol.object_agreement (i := s.receiver) (a := input k a (.object s.receiver)) rfl]
      exact hit
  next => cases tail

theorem fetched (ok : Sent k s a h v t) :
    Protocol.Fetched (ops s) (input k a (.object s.receiver)) h (.normal (some v),t) := by
  have h0 := ok .es2025
  cases k <;> exact h0

theorem dispatched (ok : Sent k s a h v t) :
    ∃ u, Get getter h s.receiver k.key (.object s.receiver) 3 (.normal (.object s.id),u) ∧
      Called s u (.object s.id) (.object s.receiver)
        (input k a (.object s.receiver)).actuals (.normal v,t) := by
  obtain ⟨f,u,read,applied⟩ := Protocol.Then.success (fetched ok)
  change StringScripts.lookup h s.receiver
    (.symbol (StringEdition.symbol (protocol k).hook)) = _ at read
  rw [symbol] at read
  have invoked := Protocol.invoke_iff.mpr applied
  rw [Protocol.invoke] at invoked
  split at invoked
  next => cases invoked
  next =>
    split at invoked
    next =>
      obtain ⟨⟨out,w⟩,run,eq⟩ := Assign.map_some invoked
      cases out with
      | normal value =>
        cases eq
        have exec := called (s := s) (h := u) (f := f) (this := .object s.receiver)
          (args := (input k a (.object s.receiver)).actuals) (out := (.normal v,w)) run
        rw [exec.function] at read
        exact ⟨_,StringScripts.lookup_iff.mp read,exec.function ▸ exec⟩
      | _ => cases eq
    next => cases invoked

end JsProof.Test262.StringProtocolOverride
