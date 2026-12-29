import Test262ProxyRevokeRealm

/-!
§§11.2, 10.2.1.2, 13.3.6.2 and 15.10.1. The host compiles a new
Script, not a direct eval. For this ordinary function the call in
return position qualifies only in strict code. The strict transfer
itself is deliberately outside this proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRevoke
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open Proxies.Forward

structure Source where
  cooked : Text
  expected : Home
  deriving Lean.ToExpr, Repr

structure Body where
  scriptDirective : Bool
  functionDirective : Bool
  revoked : Bool
  deriving Lean.ToExpr, Repr

structure Program where
  source : Source
  body : Body
  deriving Lean.ToExpr, Repr

structure Frame where
  realm : Home
  strict : Bool

def foreign (b : Body) : Frame := ⟨.other,b.scriptDirective || b.functionDirective⟩

def stack (outer : Bool) (b : Body) : List Frame := [foreign b,⟨.caller,outer⟩]

def thisForName (f : Frame) : V :=
  if f.strict then .undef else .object f.realm.global

def tail (f : Frame) := f.strict

theorem independent (outer revoked : Bool) :
    (stack outer ⟨false,false,revoked⟩).head? = some ⟨.other,false⟩ ∧
    thisForName (foreign ⟨false,false,revoked⟩) = .object Home.other.global ∧
    tail (foreign ⟨false,false,revoked⟩) = false := ⟨rfl,rfl,rfl⟩

theorem literal_directive (revoked : Bool) :
    thisForName (foreign ⟨true,false,revoked⟩) = .undef ∧
    thisForName (foreign ⟨false,true,revoked⟩) = .undef ∧
    tail (foreign ⟨true,false,revoked⟩) = true ∧
    tail (foreign ⟨false,true,revoked⟩) = true := ⟨rfl,rfl,rfl,rfl⟩

def invoke (b : Body) := Forward.call machine 2 (if b.revoked then post else fresh) innerId .undef []

def verify (p : Program) : Bool :=
  !tail (foreign p.body) &&
    match invoke p.body with
    | some (.typeError,h) => matchesError h (foreign p.body).realm p.source.expected
    | _ => false

theorem verify_iff (p : Program) : verify p = true ↔
    p.body.scriptDirective = false ∧ p.body.functionDirective = false ∧
    p.body.revoked = true ∧ p.source.expected = .other := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true',tail,foreign,Bool.or_eq_false_iff]
  cases rev : p.body.revoked with
  | false =>
    have live : invoke p.body = some (.normal .undef,fresh) := by rw [invoke,rev];exact before
    rw [live]
    exact ⟨fun h => False.elim (Bool.noConfusion h.2),fun h => False.elim (Bool.noConfusion h.2.2.1)⟩
  | true =>
    have dead : invoke p.body = some (.typeError,post) := by rw [invoke,rev];exact disabled.2.2
    rw [dead]
    constructor
    · rintro ⟨⟨outside,inside⟩,same⟩
      exact ⟨outside,inside,rfl,((post_error _ _).mp same).symm⟩
    · rintro ⟨outside,inside,_,same⟩
      exact ⟨⟨outside,inside⟩,(post_error _ _).mpr same.symm⟩

structure Observed (p : Program) : Prop where
  outer : (stack true p.body).head? = some ⟨.other,false⟩
  thisValue : thisForName (foreign p.body) = .object Home.other.global
  noTailTransfer : tail (foreign p.body) = false
  fromRecord : read fresh resultId "proxy" = some (.object innerId) ∧
    read fresh resultId "revoke" = some (.object otherId)
  acquired : p.body.revoked = true
  released : Revocation.revoke fresh = (.normal .undef,post) ∧ machine.links post innerId = .revoked
  failed : invoke p.body = some (.typeError,post)
  thrown : matchesError post (foreign p.body).realm p.source.expected = true
  distinct : matchesError post (foreign p.body).realm .caller = false

theorem verified {p} (ok : verify p = true) : Observed p := by
  obtain ⟨outside,inside,revoked,expected⟩ := (verify_iff p).mp ok
  have localMode : foreign p.body = ⟨.other,false⟩ := by rw [foreign,outside,inside];rfl
  refine ⟨?_,?_,?_,selected,revoked,⟨disabled.1,disabled.2.1⟩,?_,?_,?_⟩
  · rw [stack,localMode];rfl
  · rw [localMode];rfl
  · rw [localMode];rfl
  · rw [invoke,revoked];exact disabled.2.2
  · exact (post_error _ _).mpr expected.symm
  · exact Bool.eq_false_iff.mpr (fun e => by cases (post_error .other .caller).mp e)

end JsProof.Test262.ProxyRevoke
