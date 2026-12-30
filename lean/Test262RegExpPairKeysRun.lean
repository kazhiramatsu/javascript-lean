import Test262RegExpPairKeysEnumerate

/-! The four Script forms share actual RegExp result allocation.
All lexical reads and writes must succeed in both Script modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpReferences (initial)
open RegExpGroupView (Bound bound Child child accessed)

inductive Program where
  | inlinePairs (rs : List Single)
  | assigned (name : String) (rs : List Request)
  | constant (owner : String) (p : Literal) (out : String) (s : Text) (qs : List Expect)
  | keys (owner : String) (p : Literal) (rs : List KeyCheck)
  deriving Lean.ToExpr

def run : Program → Option World
  | .inlinePairs rs => inlineCalls rs initial
  | .assigned name rs => do
    let e ← RegExpTrack.start initial false [name]
    repeated name rs true e initial
  | .constant owner p out s qs => do
    let (x,e,h) ← install true owner [out] p
    let (i,u) ← invoke owner p x e s h
    let j ← child u i RegExpIndices.key
    let t ← e.initialize (key out) (.object j)
    inspectAll (.localRef t out j) qs u
  | .keys owner p rs => do
    let (x,e,h) ← install false owner [] p
    enumerate owner p x e rs h

inductive Ran : Program → World → Prop where
  | inlinePairs : Calls rs initial t → Ran (.inlinePairs rs) t
  | assigned : (∀ strict, RegExpTrack.Started initial strict false [name] e) →
      Repeated name rs true e initial t → Ran (.assigned name rs) t
  | constant : Installed true owner [out] p x e h → Invoked owner p x e s h i u →
      Child u i RegExpIndices.key j → (∀ strict, Bound strict e out j next) →
      InspectedAll (.localRef next out j) qs u t → Ran (.constant owner p out s qs) t
  | keys : Installed false owner [] p x e h → Enumerated owner p x e rs h t →
      Ran (.keys owner p rs) t

theorem ran {program : Program} (ok : run program = some t) : Ran program t := by
  cases program with
  | inlinePairs => exact .inlinePairs (called ok)
  | assigned =>
    obtain ⟨e,scope,done⟩ := Assign.bind_some_iff.mp ok
    exact .assigned (fun strict => RegExpTrack.started strict scope) (repeated_ok done)
  | constant =>
    obtain ⟨⟨x,e,h⟩,init,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,u⟩,call,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨j,field,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨next,cell,done⟩ := Assign.bind_some_iff.mp more
    exact .constant (installed init) (invoked call) (accessed field)
      (fun strict => bound strict cell) (seen done)
  | keys =>
    obtain ⟨⟨x,e,h⟩,init,done⟩ := Assign.bind_some_iff.mp ok
    exact .keys (installed init) (enumerated done)

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ t, Ran p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t => exact ⟨t,ran hit⟩

end JsProof.Test262.RegExpPairKeys
