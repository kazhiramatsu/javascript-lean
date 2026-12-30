import Test262RegExpUnitEscapeParts

/-! One state chain across the ordinary and abrupt paths. The
preflight covers precisely the closed eval sources. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 4800000
namespace JsProof.Test262.RegExpUnitEscape
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open StringFlags (Realm)
open RegExpRawUnits (walk Ticket initial Row)
open RegExpBadFixed (rejected Rejected rejects)
open RegExpDynamicChecks (Extends checks Expected)
open RegExpLineTable (thunk)
open RegExpInvalid (syntaxPrototype)

def check (p : Program) :=
  success initial p.valid && p.errors.all (checks rejects)

def Permitted (p : Program) (grant : Text → Bool) :=
  RegExpRawUnits.Permitted grant p.valid ∧ ∀ s ∈ p.errors, grant s = true

def Errors (p : Program) (grant : Text → Bool) (r : Realm) (t : World) :=
  RegExpDynamicChecks.Ran Rejected r.heap p.errors t ∧
    ∀ s ∈ p.errors, ∃ h, Expected Rejected h s ∧
      RegExpDynamicSyntax.evaluate grant rejects s syntaxPrototype (thunk h) =
        some (.throwValue (.object (RegExpDynamicChecks.next h).1),
          (RegExpDynamicChecks.next h).2)

def Verified (p : Program) :=
  ∃ r t, Extends r.heap ∧ Extends t ∧ t.nodes.length = r.heap.nodes.length + 2*p.errors.length ∧
    ∀ grant, Permitted p grant → RegExpRawUnits.Ran grant initial p.valid r ∧ Errors p grant r t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨normal,failed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,done,keptInitial⟩ := completed normal
  obtain ⟨t,errors,live⟩ := RegExpDynamicChecks.sequence (fun _ => rejected) keptInitial failed
  refine ⟨u,t,keptInitial,live,errors.growth,?_⟩
  intro grant allowed
  refine ⟨RegExpRawUnits.walked done allowed.1,errors,?_⟩
  intro s mem
  obtain ⟨h,expected⟩ := errors.each mem
  exact ⟨h,expected,(RegExpDynamicSyntax.evaluate_iff (fun _ => rejected)).mpr
    (expected.throws grant (allowed.2 _ mem))⟩

theorem allowed (p : Program) : Permitted p (fun _ => true) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro q _
  cases q.origin <;> first | exact True.intro | rfl

end JsProof.Test262.RegExpUnitEscape
