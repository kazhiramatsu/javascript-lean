import Test262SmSuperProxyChainTraps

/-!
An ordinary prefix of misses leads to the first live Proxy. A zero budget or a shadowing own property returns no derivation. Dispatch proves receiver preservation before invoking either exotic method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxyChain
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
open Proxies
/-- Only ordinary misses before a live proxy are admitted. Its target and
    handler are interpreted by the existing exotic method algorithms. -/
def seek (h : State) (k : Key) : Nat → Nat → Option Nat
  | 0,_ => none
  | fuel+1,i =>
    match links h i with
    | .ordinary => do
      let o ← h.node i
      let none := o.own k | none
      let some parent := o.prototype | none
      seek h k fuel parent
    | .live .. => some i
    | .revoked => none

inductive Reaches (h : State) (k : Key) : Nat → Nat → Nat → Prop where
  | proxy : links h i = .live t owner → Reaches h k (n+1) i i
  | parent : links h i = .ordinary → h.node i = some o → o.own k = none →
      o.prototype = some prior → Reaches h k n prior target → Reaches h k (n+1) i target

variable {h : State} {k : Key} {n i proxy : Nat}

theorem seek_iff : seek h k n i = some proxy ↔ Reaches h k n i proxy := by
  constructor
  · intro ok
    induction n generalizing i with
    | zero => cases ok
    | succ n ih =>
      rw [seek] at ok
      cases eq : links h i with
      | revoked => rw [eq] at ok;cases ok
      | live t o =>
        rw [eq] at ok
        cases ok
        exact .proxy eq
      | ordinary =>
        rw [eq] at ok
        obtain ⟨o,node,tail⟩ := unpack ok
        cases own : o.own k with
        | some d => rw [own] at tail;cases tail
        | none =>
          rw [own] at tail
          cases parent : o.prototype with
          | none => rw [parent] at tail;cases tail
          | some p =>
            rw [parent] at tail
            exact .parent eq node own parent (ih tail)
  · intro ok
    induction ok with
    | proxy live => rw [seek,live]
    | parent ordinary node missing next _ ih =>
      rw [seek,ordinary]
      dsimp only
      refine repack node ?_
      rw [missing,next]
      exact ih

def readVia (p : Claims) (h : State) (base : Nat) (k : Key) (recv : V) :=
  (seek h k 4 base).bind fun proxy => Proxies.get (traps p) closed h proxy k recv

def writeVia (p : Claims) (h : State) (base : Nat) (k : Key) (v recv : V) :=
  (seek h k 4 base).bind fun proxy => Proxies.set (traps p) closed h proxy k v recv

def lookupSuper (h : State) (home self : Nat) :=
  SuperRef.resolve home (fun t => some (.normal (.object self),t))
    (fun t => some (.normal (str "prop"),t)) h

abbrev Dispatch (h : State) (home base recv proxy : Nat) :=
  lookupSuper h home recv = some (.normal (SmSuperHome.raw base "prop" (.object recv)),h) ∧
  Reaches h prop 4 base proxy

def assign (p : Claims) (h : State) (home self : Nat) (v : V) := do
  let (.normal ⟨.object base,.primitive (.text k),receiver⟩,t) ← lookupSuper h home self | none
  writeVia p t base (.string k) v receiver

def retrieve (p : Claims) (h : State) (home self : Nat) := do
  let (.normal ⟨.object base,.primitive (.text k),receiver⟩,t) ← lookupSuper h home self | none
  readVia p t base (.string k) receiver

theorem reached {home base self} (ok : Dispatch h home base self proxy) (p : Claims) (v : V) :
    assign p h home self v = Proxies.set (traps p) closed h proxy prop v (.object self) ∧
    retrieve p h home self = Proxies.get (traps p) closed h proxy prop (.object self) := by
  have got := seek_iff.mpr ok.2
  constructor
  · rw [assign,ok.1]
    change writeVia _ _ base prop _ _ = _
    rw [writeVia,got];rfl
  · rw [retrieve,ok.1]
    change readVia _ _ base prop _ = _
    rw [readVia,got];rfl

end JsProof.Test262.SmSuperProxyChain
