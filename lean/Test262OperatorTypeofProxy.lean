import Test262ProxyCreateCalls
import Test262AccessorCatalogueAccess
import Test262AnnexPropertyHeap

/-!
Observe two fresh Proxy objects and two independently revoked objects in a single store. Revoked callable proxies retain [[Call]], even though attempting a call produces TypeError. The result check never calls a handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorTypeof
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open IntrinsicType (typeOf)
open AnnexProperty (allowed permit)

namespace Proxy
open ProxyCreate (World Entity Cell Shape Creation create declare invoke shape_preserved)

def op (revocable fn : Bool) : Creation :=
  ⟨if revocable then .revocable else .constructor,
    .object (if fn then .function else .empty),.object .empty⟩

def observe (s : World) (i : Nat) : Option V := do
  let shape ← s.shape (.proxy i)
  pure (typeOf (fun _ => shape.canCall) (.object i))

theorem observe_shape {s : World} {i c} (hit : ProxyCreate.cell s.cells i = some c) :
    observe s i = some c.shape.typeOf ∧
    observe (ProxyCreate.revoked s i) i = some c.shape.typeOf := by
  have live : s.shape (.proxy i) = some c.shape := repack hit rfl
  constructor
  · exact repack live rfl
  · exact repack (shape_preserved hit) rfl

/-- Revocation clears the delegation slots and keeps the call method.
Invoking that method now throws even though typeof returns "function". -/
theorem after_revoke {s : World} {i c} (hit : ProxyCreate.cell s.cells i = some c)
    (held : c.held = true) (canCall : c.shape.canCall = true) (fuel : Nat) :
    observe (ProxyCreate.revoked s i) i = some (str "function") ∧
    ProxyCreate.call (ProxyCreate.revoked s i) (fuel+1) (.proxy i) =
      some (.error .revoked,ProxyCreate.revoked s i) := by
  refine ⟨?_,ProxyCreate.call_after_revoke hit held canCall fuel⟩
  rw [(observe_shape hit).2,Shape.typeOf,canCall]
  rfl

def fresh (s : World) (fn : Bool) : Option (V × World) := do
  let .ok (.proxy i,t) ← create s (op false fn) | none
  pure (← observe t i,t)

def through (s : World) (x : String) (fn : Bool) : Option (V × World) := do
  let t ← declare s x (.create (op true fn))
  let (.ok .undef,u) ← invoke t (.revoke x) false | none
  let .proxy i ← u.resolve (.proxy x) | none
  pure (← observe u i,u)

def Through (s : World) (x : String) (fn : Bool) (v : V) (u : World) :=
  ∃ r a t i, ProxyCreate.Creates s (op true fn) (.ok (r,a)) ∧
    a.bind x r = some t ∧ invoke t (.revoke x) false = some (.ok .undef,u) ∧
    u.resolve (.proxy x) = some (.proxy i) ∧ observe u i = some v

theorem through_iff {s x b v u} : through s x b = some (v,u) ↔ Through s x b v u := by
  constructor
  · intro ok
    obtain ⟨t,declared,ok⟩ := unpack ok
    obtain ⟨result,created,bound⟩ := unpack declared
    cases result with
    | error => cases bound
    | ok result =>
      obtain ⟨r,a⟩ := result
      obtain ⟨⟨result,_⟩,revoked,ok⟩ := unpack ok
      cases result with
      | error => cases ok
      | ok result =>
        cases result with
        | object | symbol => cases ok
        | primitive value =>
          cases value <;> try cases ok
          obtain ⟨entity,read,ok⟩ := unpack ok
          cases entity <;> try cases ok
          obtain ⟨_,seen,ok⟩ := unpack ok
          cases ok
          exact ⟨r,a,t,_,ProxyCreate.create_iff.mp created,bound,revoked,read,seen⟩
  · rintro ⟨r,a,t,i,created,bound,revoked,read,seen⟩
    exact repack (repack (ProxyCreate.create_iff.mpr created) bound)
      (repack revoked (repack read (repack seen rfl)))

structure Trial where
  callable : Bool
  expected : Text
  deriving Lean.ToExpr

structure Plan where
  a : Trial
  b : Trial
  c : Trial
  d : Trial
  deriving Lean.ToExpr

def check (t : Trial) (v : V) := decide (v = .primitive (.text t.expected))

def run (p : Plan) : Option World := do
  let (a,s) ← fresh (ProxyCreate.start .plain) p.a.callable
  guard (check p.a a)
  let (b,s) ← fresh s p.b.callable
  guard (check p.b b)
  let (c,s) ← through s "rp1" p.c.callable
  guard (check p.c c)
  let (d,s) ← through s "rp2" p.d.callable
  guard (check p.d d)
  pure s

def Ran (p : Plan) (t : World) :=
  ∃ a b c,
    fresh (ProxyCreate.start .plain) p.a.callable = some (.primitive (.text p.a.expected),a) ∧
    fresh a p.b.callable = some (.primitive (.text p.b.expected),b) ∧
    Through b "rp1" p.c.callable (.primitive (.text p.c.expected)) c ∧
    Through c "rp2" p.d.callable (.primitive (.text p.d.expected)) t

theorem run_iff {p t} : run p = some t ↔ Ran p t := by
  constructor
  · intro ok
    obtain ⟨⟨v,a⟩,first,ok⟩ := unpack ok
    obtain ⟨_,pass₁,ok⟩ := unpack ok
    obtain ⟨⟨w,b⟩,second,ok⟩ := unpack ok
    obtain ⟨_,pass₂,ok⟩ := unpack ok
    obtain ⟨⟨x,c⟩,third,ok⟩ := unpack ok
    obtain ⟨_,pass₃,ok⟩ := unpack ok
    obtain ⟨⟨y,d⟩,fourth,ok⟩ := unpack ok
    obtain ⟨_,pass₄,ok⟩ := unpack ok
    cases ok
    rw [of_decide_eq_true (allowed pass₁)] at first
    rw [of_decide_eq_true (allowed pass₂)] at second
    rw [of_decide_eq_true (allowed pass₃)] at third
    rw [of_decide_eq_true (allowed pass₄)] at fourth
    exact ⟨a,b,c,first,second,through_iff.mp third,through_iff.mp fourth⟩
  · rintro ⟨a,b,c,first,second,third,fourth⟩
    exact repack first (repack (permit (decide_eq_true rfl))
      (repack second (repack (permit (decide_eq_true rfl))
        (repack (through_iff.mpr third) (repack (permit (decide_eq_true rfl))
          (repack (through_iff.mpr fourth) (repack (permit (decide_eq_true rfl)) rfl)))))))

end Proxy

end JsProof.Test262.OperatorTypeof
