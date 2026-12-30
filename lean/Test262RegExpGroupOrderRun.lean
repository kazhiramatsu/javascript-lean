import Test262RegExpGroupOrderList

/-! Both match operations share the same realm and lexical state.
The first operation records key order before any setter is installed.
The second operation tests a descriptor in the resulting heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpGroupOrder
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)


structure Program where
  first : First
  last : Monitor
  deriving Lean.ToExpr

def Program.bindings (p : Program) := p.first.binding.toList ++ p.last.names

def setup (p : Program) : Option (Env × World) := do
  let e ← RegExpTrack.start initial false p.bindings
  beginWith e initial p.first

def finish (p : Program) (s : Env × World) := monitor p.last s.1 s.2

def run (p : Program) := (setup p).bind (finish p)

def Ran (p : Program) (f : Env) (t : World) :=
  ∃ e b u, (∀ strict, RegExpTrack.Started initial strict false p.bindings e) ∧
    Began e initial p.first b u ∧ Monitored p.last b u f t

theorem ran (ok : run p = some (f,t)) : Ran p f t := by
  obtain ⟨⟨b,u⟩,first,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨e,start,hit⟩ := Assign.bind_some_iff.mp first
  exact ⟨e,b,u,fun strict => RegExpTrack.started strict start,began hit,monitored last⟩

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ f t, Ran p f t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some z =>
    obtain ⟨f,t⟩ := z
    exact ⟨f,t,ran hit⟩

end JsProof.Test262.RegExpGroupOrder
