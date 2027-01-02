import JModelDateReceiver

/-!
Call the method with a body supplied by the caller. Only an early
TypeError leads to the error allocation. No branch calls the setter
argument's conversion hook after a failed receiver check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateGate
open Test262 Test262.DateBrand
open Objects Objects.Dates
open DateRealm (Realm Live)
open GeneratorMeta (V key str)
open Flow (Plan Runs System)

variable {Q R : Type} {sys : System Store Q R}
  {w t : Store} {r : Realm} {m : Method} {v : V}
  {strict : Bool} {seed : SymbolId} {args : List V}

variable {self : V} {x : Receiver} {A : Type} {body : Body Q R A}

def handle (r : Realm) : Objects.Completion A → Code Q R Unit
  | .typeError => exception r
  | _ => .blocked "expected a receiver TypeError"

def attempt (r : Realm) (v : V) (args : List V) (body : Body Q R A) (x : Receiver) :
    Code Q R Unit :=
  (receiver r v x).bind fun self => (enter self args body).bind (handle r)

theorem skips_body (pre : Bare w v) :
    Runs sys (attempt r v args body x) w () t ↔
      ∃ self u, Runs sys (receiver r v x) w self u ∧
        skips sys u self args ∧ Runs sys (exception r) u () t := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨self,u,found,rest⟩
    obtain ⟨out,z,began,thrown⟩ := Runs.bind_iff.mp rest
    have missingSlot := (missing pre found).2
    obtain ⟨rfl,rfl⟩ := (rejected missingSlot).mp began
    exact ⟨self,u,found,slot_iff.mpr missingSlot,thrown⟩
  · rintro ⟨self,u,found,early,thrown⟩
    exact ⟨self,u,found,Runs.bind_iff.mpr ⟨_,u,early _ body,thrown⟩⟩

theorem unused {B : Type} {second : Body Q R B} (pre : Bare w v) :
    Runs sys (attempt r v args body x) w () t ↔ Runs sys (attempt r v args second x) w () t := by
  rw [skips_body pre,skips_body pre]

theorem effects (live : Live r m w) (ref : Bare w v)
    (run : Runs sys (attempt r v args body x) w () t) :
    ∃ self u, Evaluated r w v x self u ∧ Rejected u self args ∧ DateRealm.Caught r u t ∧
      w.extendsHeap u ∧ u.extendsHeap t := by
  obtain ⟨self,u,eval,early,raise⟩ := (skips_body ref).mp run
  have kept := (missing ref eval).1
  obtain ⟨caught,preserve⟩ := caught (live.preserved kept) raise
  exact ⟨self,u,received.mp eval,bypassed.mp early,caught,kept,preserve⟩

end JsProof.JSCert.Registered.DateGate
