import Test262RegExpTextSeparatorOps

/-! Connect String.prototype.split's GetMethod and Call to the
native RegExp @@split operation, with the original receiver as the
first argument even for borrowed calls. The species operation and
all probes retain their own post-heaps. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTextSeparator
open Objects
open StringScripts (World State getter)
open Values (Text)
open StringFlags (Realm create)
open RegExpContext (Literal)
open Objects.RegExpContext (Rule)
open Strings.Protocol (Input getV Executed)
open RegExpProtocol (Kind)

def splitId : ObjectId := Kind.split.index

def call (scope : StringFlags.Scope) (x : Source) (p : Literal)
    (h : World) (f self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  if f = .object splitId then
    let [v,lim] := args | none
    RegExpSplit.run (ops scope x p) h self v lim
  else none

def library (scope : StringFlags.Scope) (x : Source) (p : Literal) :
    Strings.Protocol.Ops State :=
  let lib := StringFlags.ops scope
  {lib with strings.conversion := {lib.strings.conversion with
    callable := fun _ f => decide (f = .object splitId)
    call := call scope x p}}

def request (v : Objects.Value) (i : ObjectId) (lim : Objects.Value) : Input :=
  ⟨.split,v,.object i,lim⟩

def split (r : Realm) (x : Source) (p : Literal) (i : ObjectId) (v lim : Objects.Value) :
    Option (ObjectId × World) := do
  if Strings.nullish v then none
  else
    let (.normal method,t) ← getV (library r.scope x p) r.heap (request v i lim) | none
    if method = .object splitId then
      let (.normal (.object array),u) ← RegExpSplit.run (ops r.scope x p) t (.object i) v lim
        | none
      if (u.node array).isSome then return (array,u) else none
    else none

structure Applied (r : Realm) (x : Source) (p : Literal) (i : ObjectId) (v lim : Objects.Value)
    (array : ObjectId) (u : World) : Prop where
  semantics : Executed .es2025 (library r.scope x p) (request v i lim) r.heap
    (.normal (some (.object array)),u)
  delegated : ∃ t, getV (library r.scope x p) r.heap (request v i lim) =
    some (.normal (.object splitId),t) ∧
    RegExpSplit.Applied (ops r.scope x p) t (.object i) v lim (.normal (.object array),u)
  provenance : RegExpArrayResult.Classified 1 array u

theorem applied (ok : split r x p i v lim = some (array,u)) : Applied r x p i v lim array u := by
  unfold split at ok
  split at ok
  next => cases ok
  next defined =>
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next fn t =>
      split at rest
      next native =>
        subst fn
        obtain ⟨_,called,tail⟩ := Assign.bind_some_iff.mp rest
        split at tail
        next =>
          split at tail
          case isFalse => cases tail
          rename_i present
          cases tail
          have acted := RegExpSplit.run_iff.mp called
          have delivered : call r.scope x p t (.object splitId) (.object i) [v,lim] =
              some (.normal (.object array),u) := by
            rw [call,ite_eq_left rfl]
            exact called
          refine ⟨?_,⟨t,hit,acted⟩,?_⟩
          · rw [Executed,request]
            dsimp only
            rw [ite_eq_right defined]
            exact Strings.Protocol.Then.normal hit
              (.called (out := (.normal (.object array),u)) rfl (decide_eq_true rfl) delivered)
          · cases node : u.node array with
            | none => rw [node] at present;cases present
            | some obj => exact RegExpSplit.classified acted node
        next => cases tail
      next => cases rest
    next => cases rest

def lookup (h : World) (v : Objects.Value) : Option World := do
  let (.normal method,t) ← StringSplit.lookup h v StringSplit.splitKey | none
  if method = .object methodId then return t else none

theorem looked (ok : lookup h v = some t) :
    StringSplit.Lookup h StringSplit.splitKey (.object methodId) v t := by
  obtain ⟨_,found,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next f u =>
    split at tail
    next yes => subst f;cases tail;exact StringSplit.looked found
    next => cases tail
  next => cases tail

end JsProof.Test262.RegExpTextSeparator
