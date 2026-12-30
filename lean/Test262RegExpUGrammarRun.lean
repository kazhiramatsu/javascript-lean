import Test262RegExpUGrammarObserve

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000
namespace JsProof.Test262.RegExpUGrammar
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open StringFlags (Realm)
open RegExpRawUnits (initial Ticket)
open RegExpPointReference (Row)
open RegExpDynamicChecks (checks Extends Expected)
open RegExpEarlyEscape (rejects Rejected rejected)

abbrev Program := List Entry

def walk : Realm → Program → Option Realm
  | r,[] => some r
  | r,x::xs => do walk (← step r x) xs

inductive Ran (grant : Text → Bool) : Realm → Program → Realm → Prop where
  | done : Ran grant r [] r
  | next : Step grant r x t → Ran grant t xs u → Ran grant r (x::xs) u

def Permitted (grant : Text → Bool) (p : Program) := ∀ e ∈ p, e.allowed grant

theorem walked (ok : walk r xs = some t) (known : Extends r.heap) (allow : Permitted g xs) :
    Ran g r xs t ∧ Extends t.heap := by
  induction xs generalizing r with
  | nil => cases ok;exact ⟨.done,known⟩
  | cons x xs ih =>
    obtain ⟨u,one,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨hit,known⟩ := stepped one known (allow _ (.head _))
    obtain ⟨later,saved⟩ := ih rest known (fun x mem => allow x (.tail _ mem))
    exact ⟨.next hit later,saved⟩

def check (p : Program) := (walk initial p).isSome

def Verified (p : Program) := ∃ t, ∀ grant, Permitted grant p → Ran grant initial p t ∧ Extends t.heap

theorem verified (ok : check p = true) : Verified p := by
  cases hit : walk initial p with
  | none => rw [check,hit] at ok;cases ok
  | some u => exact ⟨u,fun _ permit => walked hit (fun _ _ old => old) permit⟩

theorem enabled (p : Program) : Permitted (fun _ => true) p := by
  intro e _
  cases e <;> first | exact True.intro | rfl

end JsProof.Test262.RegExpUGrammar
