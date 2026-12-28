import Test262EvalOtherRealmContext

/-!
PerformEval steps 3, 12–18, 22 and 28. Indirect calls select the realm of the imported intrinsic. A caller strict directive cannot force a non-strict string to be evaluated in a private variable environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalOtherRealm
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects.Compound
open EvalCells (Store root top readValue read_iff_value context absent absent_iff)
open EvalVisibility (Body Recovered inner recovered)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)

def dispatch (callee : Nat) (code : Text) (caller : Bool) (s : Realms) :
    Option (EvalResult.Completion × Realms) := do
  let (realm,k) ← reference callee
  guard (k = evalId)
  let (c,t) ← EvalResult.perform (EvalVisibility.engine .noLeak) true
    ⟨caller,false⟩ (.primitive (.text code)) (s.atRealm realm)
  pure (c,s.write realm t)

def Called (callee : Nat) (code : Text) (caller : Bool) (s : Realms)
    (c : EvalResult.Completion) (t : Realms) :=
  ∃ r u, reference callee = some (r,evalId) ∧
    EvalResult.Performs (EvalVisibility.engine .noLeak) true
      ⟨caller,false⟩ (.primitive (.text code)) (s.atRealm r) c u ∧ t = s.write r u

theorem dispatch_iff {callee code caller s c t} :
    dispatch callee code caller s = some (c,t) ↔ Called callee code caller s c t := by
  constructor
  · intro ok
    obtain ⟨⟨r,k⟩,ref,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    obtain ⟨⟨d,u⟩,done,ok⟩ := unpack ok
    cases ok
    rw [allowed eq] at ref
    exact ⟨r,u,ref,EvalResult.perform_iff.mp done,rfl⟩
  · rintro ⟨r,u,found,done,rfl⟩
    exact repack found (repack (permit rfl) (repack (EvalResult.perform_iff.mpr done) rfl))

theorem Called.preserves {callee code caller s c t r q}
    (ok : Called callee code caller s c t)
    (ref : reference callee = some (r,evalId)) (diff : r ≠ q) :
    t.atRealm q = s.atRealm q := by
  obtain ⟨i,u,atId,_,rfl⟩ := ok
  rw [ref] at atId
  cases atId
  exact isolated s r q u diff

def programBody (name : String) (n : Nat) : Body :=
  ⟨false,name,.binding n⟩

def invoke (name : String) (n : Nat) :=
  EvalVisibility.evaluate .noLeak false false (programBody name n) fresh

theorem route {name n code u}
    (read : inner code = some (programBody name n))
    (ran : invoke name n = some (.empty,u)) (caller : Bool) :
    Called otherEvalRef code caller initial (.normal .undef) ⟨entry,u⟩ := by
  refine ⟨.other,u,rfl,EvalResult.perform_iff.mp ?_,rfl⟩
  have decoded : (EvalVisibility.engine .noLeak).parse code =
      some (.body false (programBody name n)) :=
    repack read rfl
  exact EvalResult.completed (site := ⟨caller,false⟩) (c := .empty) (s := fresh) (t := u) decoded ran

theorem no_leak {code caller s c t}
    (ok : Called otherEvalRef code caller s c t) :
    t.home = s.home := ok.preserves (r := .other) (q := .home) rfl (by decide)

end JsProof.Test262.EvalOtherRealm
