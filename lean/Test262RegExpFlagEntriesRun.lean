import Test262RegExpFlagEntriesReadField
import Test262RegExpFlagEntriesBorrow

/-! The entry list is read in declaration order on the prototype,
then by the indexed assertion helper and the borrowed-call helper.
All calls in a Script share the same heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagEntries
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpFlagViews (create Created created initial native argument Arg build proxyName callVia
  typeError fresh)
open RegExpModifier (Source)

inductive Call where
  | native (s : Source) (expected : List Bool)
  | rejects (a : Arg)
  deriving Lean.ToExpr

structure Program where
  flags : List Flag
  calls : List Call
  deriving Lean.ToExpr

def run (fs : List Flag) : StringFlags.Realm → List Call → Option StringFlags.Realm
  | r,[] => some r
  | r,.native s bs :: cs => do
    let (i,t) ← create r s
    if verify t i s.x.code fs bs then run fs t cs else none
  | r,.rejects a :: cs => do
    let h ← failAll r fs a
    run fs {r with heap := h} cs

inductive Ran (fs : List Flag) : StringFlags.Realm → List Call → StringFlags.Realm → Prop
  | done : Ran fs r [] r
  | success : Created r s i t → Fields t i s.x.code fs bs →
    Ran fs t cs u → Ran fs r (.native s bs :: cs) u
  | failure : Failed r fs a h → Ran fs {r with heap := h} cs t →
    Ran fs r (.rejects a :: cs) t

theorem ran (ok : run fs r cs = some t) : Ran fs r cs t := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    cases c with
    | native s bs =>
      obtain ⟨⟨i,u⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
      dsimp only at ok
      split at ok
      next all =>
        have freshRx := created made
        exact .success freshRx (fields freshRx.flags all) (ih ok)
      next => cases ok
    | rejects a =>
      obtain ⟨_,hit,ok⟩ := Assign.bind_some_iff.mp ok
      exact .failure (failed hit) (ih ok)

def check (p : Program) := before p.flags && (run p.flags initial p.calls).isSome
def Verified (p : Program) := Before p.flags ∧ ∃ t, Ran p.flags initial p.calls t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨prototype_read a,?_⟩
  cases e : run p.flags initial p.calls with
  | none => rw [e] at b;cases b
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.RegExpFlagEntries
