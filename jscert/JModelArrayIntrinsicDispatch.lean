import JModelArrayIntrinsicProxy

/-!
Test callability after the join lookup. Retain the resulting heap for
classification and the inherited tag lookup. For a required TypeError
the same successful lookup witnesses revocation, without a second trap.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V)
open Test262.ObjectTag (World link)
open Test262.ObjectTag.TagFlow (Code Answer)
open Test262.ArrayIntrinsic (Expect tagger isCallable Exact Dispatched)
open Flow.Linear (machine effect require require_iff)
open Flow.ObjectEffect (normal normal_iff)
open ArrayJoin (joinKey)
variable {h t u : World} {i : ObjectId} {v : V} {r : Answer} {e : Expect}

def display (i : ObjectId) : Code Answer :=
  Flow.OrdinaryTag.showTag tagger access (.object i)

theorem display_iff : Run (display i) u (r,t) ↔ Tagging.run tagger u (.object i) = some (r,t) := by
  rw [run_iff,display,Flow.OrdinaryTag.show_effect reads]

def Cause (u : World) (i : ObjectId) (v : V) (e : Expect) :=
  e = .throws false → v = .undef ∧ link u i = .revoked ∧
    Arrays.classify tagger.brands u (.object i) u.nodes.length = some .typeError

theorem reason_iff (found : Run (access i joinKey (.object i)) h (.normal v,u))
    (shown : Run (display i) u (r,t)) : Cause u i v e ↔ Exact h i e := by
  have lookup := access_iff.mp found
  constructor
  · intro cause error
    obtain ⟨rfl,dead,classification⟩ := cause error
    exact ⟨u,lookup,dead,ArrayIntrinsic.revoked_during_get lookup classification⟩
  · intro cause error
    obtain ⟨other,read,revoked,rejected,_⟩ := cause error
    have eq := Option.some.inj (lookup.symm.trans read)
    cases eq
    obtain ⟨status,computed⟩ :=
      Tagging.enough (display_iff.mp shown) i u (by rfl)
    cases (Arrays.classify_sound computed).deterministic rejected
    exact ⟨rfl,revoked,computed⟩

def verifyReason (i : ObjectId) (v : V) : Expect → Code Answer
  | .throws false => .read fun u =>
    require (v = .undef ∧ link u i = .revoked ∧
      Arrays.classify tagger.brands u (.object i) u.nodes.length = some .typeError) (display i)
  | _ => display i

theorem reason : Run (verifyReason i v e) u (r,t) ↔ Cause u i v e ∧ Run (display i) u (r,t) := by
  have other {a : Expect} (ne : a ≠ .throws false) :
      Run (display i) u (r,t) ↔ Cause u i v a ∧ Run (display i) u (r,t) :=
    ⟨fun go => ⟨fun eq => False.elim (ne eq),go⟩,And.right⟩
  cases e with
  | same => exact other (by intro eq;cases eq)
  | throws b =>
    cases b with
    | true => exact other (by intro eq; cases eq)
    | false =>
      rw [Run,Flow.VM.execution_iff,verifyReason,Flow.Runs.read_iff,require_iff]
      exact ⟨fun ⟨why,go⟩ => ⟨fun _ => why,Flow.VM.execution_iff.mpr go⟩,
        fun ⟨why,go⟩ => ⟨why rfl,Flow.VM.execution_iff.mp go⟩⟩

def fallback (i : ObjectId) (e : Expect) : Code Answer :=
  normal (access i joinKey (.object i)) fun f => .read fun u =>
    require (isCallable u f = false) (verifyReason i f e)

theorem phases : Run (fallback i e) h (r,t) ↔
    ∃ f u, Run (access i joinKey (.object i)) h (.normal f,u) ∧
      isCallable u f = false ∧ Cause u i f e ∧ Run (display i) u (r,t) := by
  rw [Run,Flow.VM.execution_iff,fallback,normal_iff]
  constructor
  · rintro ⟨f,u,read,after⟩
    obtain ⟨skip,go⟩ := require_iff.mp (Flow.Runs.read_iff.mp after)
    exact ⟨f,u,Flow.VM.execution_iff.mpr read,skip,reason.mp (Flow.VM.execution_iff.mpr go)⟩
  · rintro ⟨f,u,read,skip,rest⟩
    exact ⟨f,u,Flow.VM.execution_iff.mp read,Flow.Runs.read_iff.mpr
      (require_iff.mpr ⟨skip,Flow.VM.execution_iff.mp (reason.mpr rest)⟩)⟩

theorem fallback_iff : Run (fallback i e) h (r,t) ↔
    Dispatched h i (r,t) ∧ Exact h i e := by
  rw [phases]
  constructor
  · rintro ⟨f,u,lookup,skip,why,showed⟩
    have got := access_iff.mp lookup
    have result := display_iff.mp showed
    exact ⟨⟨ArrayJoin.stringify_iff.mp ((ArrayIntrinsic.after_get got skip).trans result),
      f,u,got,skip,Tagging.sound result⟩,(reason_iff lookup showed).mp why⟩
  · rintro ⟨⟨ran,f,u,got,skip,_⟩,why⟩
    have entry := access_iff.mpr got
    have result := ArrayJoin.stringify_iff.mpr ran
    rw [ArrayIntrinsic.after_get got skip] at result
    have showed := display_iff.mpr result
    exact ⟨f,u,entry,skip,(reason_iff entry showed).mpr why,showed⟩

theorem revoked (ran : Run (fallback i (.throws false)) h (r,t)) :
    Run (access i joinKey (.object i)) h (.normal .undef,t) ∧
    link t i = .revoked ∧
    Arrays.classify tagger.brands t (.object i) t.nodes.length = some .typeError ∧ r = .typeError := by
  obtain ⟨_,u,found,_,why,done⟩ := phases.mp ran
  obtain ⟨rfl,dead,bad⟩ := why rfl
  have finish := display_iff.mp done
  rw [Tagging.coerced (i:=i) (t:=u) (by rfl),Tagging.finish,bad] at finish
  cases finish
  exact ⟨found,dead,bad,rfl⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM
