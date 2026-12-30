import Test262TemporalTimeDesignatorCall

/-!
Model each callback's string parameter and mutable arg cell. The second
substitution uses the original string, never the result of the first.
All unrelated bindings are preserved in every initial environment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)

def Bindings (strict : Bool) (x : Text) :=
  ∀ env : TopLevel.Env, ∃ param init a b c : TopLevel.Env,
    param.read (.script strict) (key "string") = some (text x) ∧
    init.read (.script strict) (key "arg") = none ∧
    init.initialize (key "arg") (text x) = some a ∧
    a.read (.script strict) (key "arg") = some (text x) ∧
    a.assign (.script strict) (key "arg") (text (84::x)) = some b ∧
    b.read (.script strict) (key "arg") = some (text (84::x)) ∧
    b.read (.script strict) (key "string") = some (text x) ∧
    b.assign (.script strict) (key "arg") (text (32::x)) = some c ∧
    c.read (.script strict) (key "arg") = some (text (32::x)) ∧
    c.read (.script strict) (key "string") = some (text x) ∧
    c.target = env.target ∧
    ∀ k, key "arg" ≠ k → key "string" ≠ k →
      c.read (.script strict) k = env.read (.script strict) k

theorem bindings (strict : Bool) (x : Text) : Bindings strict x := by
  intro env
  let param := env.push (key "string") ⟨some (text x),true⟩
  let init := param.push (key "arg") ⟨none,true⟩
  let a := init.push (key "arg") ⟨some (text x),true⟩
  let b := a.push (key "arg") ⟨some (text (84::x)),true⟩
  let c := b.push (key "arg") ⟨some (text (32::x)),true⟩
  have ne : key "arg" ≠ key "string" := by decide
  refine ⟨param,init,a,b,c,?_,?_,TopLevel.initialize_head _ _ _ _,?_,
    TopLevel.assign_head _ _ _ _ _,?_,?_,TopLevel.assign_head _ _ _ _ _,?_,?_,rfl,?_⟩
  all_goals first | intro k k₁ k₂; simp only [c,b,a,init,param,TopLevel.read_other _ _ k₁,
    TopLevel.read_other _ _ k₂] | simp only [c,b,a,init,param,TopLevel.read_head,TopLevel.read_other _ _ ne]

def trial (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture) (i : ObjectId)
    (xs : List Action) (x : Text) (w t : World S) :=
  Sequence (Call strict r s b i x) xs w t

variable {S : Type} {w t u : World S} {r : Realm} {s : Site}
  {b : Option Fixture} {i : ObjectId} {x : Text} {a : Action}
  {p : Program} {helpers strict : Bool}
variable {xs ys zs : List Action}

theorem trials (strict : Bool) (live : Live r s w) (allowed : enabled s = true)
    (peer : Bound r w s b i) (ok : checkSteps s b xs x = true) :
    ∃ t, trial strict r s b i xs x w t ∧ w.extendsHeap t :=
  TemporalInfinity.sequenceAt (fun _ mem _ ext => call strict (live.preserved ext) allowed
    (peer.preserved ext) (TemporalZone.each_valid (Bool.and_eq_true_iff.mp ok).2 mem)) 0

def Mixed (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture) (i : ObjectId)
    (xs ys zs : List Action) (x : Text) (w t : World S) :=
  Bindings strict x ∧ ∃ u y, trial strict r s b i xs x w u ∧
    trial strict r s b i ys (84::x) u y ∧ trial strict r s b i zs (32::x) y t

theorem mixed (strict : Bool) (live : Live r s w) (allowed : enabled s = true)
    (peer : Bound r w s b i)
    (ok : (checkSteps s b xs x && checkSteps s b ys (84::x) &&
      checkSteps s b zs (32::x)) = true) :
    ∃ t, Mixed strict r s b i xs ys zs x w t ∧ w.extendsHeap t := by
  rw [Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨u,h,wu⟩ := trials strict live allowed peer ok.1.1
  obtain ⟨y,g,uy⟩ := trials strict (live.preserved wu) allowed (peer.preserved wu) ok.1.2
  have wy := World.append wu uy
  obtain ⟨t,k,yt⟩ := trials strict (live.preserved wy) allowed (peer.preserved wy) ok.2
  exact ⟨_,⟨bindings strict x,_,_,h,g,k⟩,World.append wy yt⟩

end JsProof.Test262.TemporalTimeDesignator
