import JModelClockAccess

/-!
Prove one date getter call in both directions. The row creates its own
date before entering the method. Assertions compare the actual result,
including numeric type assertions when the clock supplies the argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ClockRead
open Test262 Test262.DateGetter
open Objects Objects.Dates
open DateRealm (Live Holds Created Resolved)
open GeneratorMeta (V key ascii unpack repack)
open Flow (Plan Runs System)
variable {S : Type} {r : DateRealm.Realm} {m base : Method} {i : ObjectId}
  {w t u : World S} {e out : Epoch} {clock : Clock} {env : DateExpr.Env}
  {k : Nat} {now : Int} {q : DateGetter.Row} {xs ys rows : List DateGetter.Row}

def action (env : DateExpr.Env) (now : Int) (r : DateRealm.Realm) (q : DateGetter.Row) :
    Code S Unit :=
  (constructRow env now r q).bind fun i =>
    (Plan.send (q.method,i)).bind fun answer =>
    if q.expected.matches answer then .done () else .blocked "date getter assertion failed"

theorem accepted {check : Expect} :
    Runs (machine r)
      (if check.matches out then .done () else .blocked "date getter assertion failed") w () t ↔
    Matches out check ∧ w = t := by
  rw [← matches_iff]
  cases check.matches out with
  | true => rw [ite_eq_left rfl,Runs.done_iff,and_iff_right rfl,and_iff_right rfl]
  | false => exact ⟨(fun e => by cases e),fun e => nomatch e.1⟩

theorem returned (slot : w.internal i = some e)
    (hit : enter w (.object i) [] (getter m) = some (.normal out,w)) :
    readUTC m e = some out := by
  rw [Dates.accepted slot,getter] at hit
  cases eq : readUTC m e with
  | none => rw [eq] at hit; cases hit
  | some => rw [eq] at hit; cases hit; rfl

theorem action_iff (pre : Live r base w) :
    Runs (machine r) (action env now r q) w () t ↔ Call env now r w q t := by
  rw [action,Runs.bind_iff]
  constructor
  · rintro ⟨i,post,first,next⟩
    obtain ⟨x,e,arg,build,made⟩ := (created pre).mp first
    obtain ⟨out,_,call,finish⟩ := Runs.bind_iff.mp next
    obtain ⟨got,read,rfl⟩ := (sent made.holds.slot).mp call
    obtain ⟨matchOut,rfl⟩ := accepted.mp finish
    obtain ⟨enterOk,projection⟩ := same_heap made.holds.slot read
    exact ⟨x,e,i,out,arg,build,made,got,enterOk,projection,matchOut⟩
  · rintro ⟨x,e,i,out,arg,build,made,got,enterOk,_,matchOut⟩
    have read := returned made.holds.slot enterOk
    exact ⟨i,t,(created pre).mpr ⟨x,e,arg,build,made⟩,Runs.bind_iff.mpr
      ⟨out,t,(sent made.holds.slot).mpr ⟨got,read,rfl⟩,accepted.mpr ⟨matchOut,rfl⟩⟩⟩

theorem footprint (one : Call env now r w q t) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + 1 ∧
    ∃ e, Holds r t w.heap.nodes.length e := by
  obtain ⟨_,e,i,_,_,_,made,_⟩ := one
  have same := identity made
  exact ⟨made.extendsOld,by rw [made.alloc,grow],e,same ▸ made.holds⟩

end JsProof.JSCert.Registered.ClockRead
