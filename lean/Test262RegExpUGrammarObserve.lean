import ObjectRegExpEarlyScript
import Test262RegExpPointReference

/-! Interleave ordinary regexp execution and syntax failures in
one realm. Each ordinary call re-establishes the intrinsic prefix,
while a failing Script allocates its thunk and error only. -/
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
open RegExpLineTable (thunk)
open RegExpInvalid (syntaxPrototype)

inductive Entry where
  | observed (q : Row)
  | fault (source : Text)
  deriving Lean.ToExpr

def Entry.allowed (permit : Text → Bool) : Entry → Prop
  | .observed _ => True
  | .fault s => permit s = true

def allocated (r : Realm) : Realm := {r with heap := (RegExpDynamicChecks.next r.heap).2}

def step (r : Realm) : Entry → Option Realm
  | .observed q => do
    let t ← RegExpPointReference.step r q
    guard (RegExpUnitEscape.frame t)
    return t
  | .fault s => if checks rejects s then some (allocated r) else none

inductive Step (grant : Text → Bool) (r : Realm) : Entry → Realm → Prop where
  | observed : RegExpPointReference.Step r q t → Step grant r (.observed q) t
  | fault : Expected Rejected r.heap s → grant s = true →
      RegExpDynamicSyntax.evaluate grant rejects s syntaxPrototype (thunk r.heap) =
        some (.throwValue (.object (RegExpDynamicChecks.next r.heap).1),(allocated r).heap) →
      Step grant r (.fault s) (allocated r)

theorem stepped (ok : step r e = some u) (known : Extends r.heap)
    (permitted : Entry.allowed grant e) : Step grant r e u ∧ Extends u.heap := by
  cases e with
  | observed q =>
    obtain ⟨t,done,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,good,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨.observed (RegExpPointReference.stepped done),
      RegExpUnitEscape.extends_initial (RegExpRangeInvalid.guarded good)⟩
  | fault s =>
    rw [step] at ok
    split at ok
    next yes =>
      cases ok
      have exp := RegExpDynamicChecks.expected (fun _ => rejected) known yes
      exact ⟨.fault exp permitted ((RegExpDynamicSyntax.evaluate_iff (fun _ => rejected)).mpr
        (exp.throws grant permitted)),RegExpDynamicChecks.keep known⟩
    next => cases ok

end JsProof.Test262.RegExpUGrammar
