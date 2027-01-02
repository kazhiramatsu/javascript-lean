import JModelJSONCall
import Test262JSONDirect

/-!
The program must end in an invocation. A symbol binding can only be
installed once, before observations that use it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONDirectFile
open Test262 JSONDirect
open AsyncMachine (Ends)
open Flow.Linear (Code)

def define (name : String) : Code Binding Unit :=
  ImmutableMachine.put fun b => if b.isNone then some (some name) else none

theorem defined {b t name} : Ends (define name) b () t ↔ b = none ∧ t = some name := by
  rw [define,ImmutableMachine.update]
  cases b with
  | none =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | some => exact ⟨fun h => (nomatch h),fun ⟨h,_⟩ => nomatch h⟩

inductive Schedule : Binding → JSONDirect.Program → Prop where
  | create (allocate : Ends (define s) b () t) (tail : Schedule t more) :
      Schedule b (.create s :: more)
  | last (ran : JSONCall.Record b x expect) : Schedule b [.observe x expect]
  | more (ran : JSONCall.Record b x expect) (tail : Schedule b rest) :
      Schedule b (.observe x expect :: rest)

theorem schedule {b p} : Schedule b p ↔ Steps b p := by
  constructor
  · intro h
    induction h with
    | create put _ next =>
      obtain ⟨rfl,rfl⟩ := defined.mp put
      exact .bind next
    | last ran => exact .last (JSONCall.record.mp ran)
    | more ran _ next => exact .more (JSONCall.record.mp ran) next
  · intro h
    induction h with
    | bind _ next => exact .create (defined.mpr ⟨rfl,rfl⟩) next
    | last ran => exact .last (JSONCall.record.mpr ran)
    | more ran _ next => exact .more (JSONCall.record.mpr ran) next

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONDirect.Pass strict src ↔ Accepted sys s JSONDirect.lexAll JSONDirect.parse strict src (Schedule none) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,schedule.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,schedule.mp d⟩⟩

end JsProof.JSCert.Registered.JSONDirectFile
