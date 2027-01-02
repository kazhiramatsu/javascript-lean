import JModelDateAttempt

/-!
All listed receivers are tried in order. The receiver may be an object
created in the initial setup, so each iteration carries the saved value,
the method and the setter argument into the extended world.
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

variable {A : Type} {body : Body Q R A} {xs : List Receiver}

abbrev many (r : Realm) (v : V) (args : List V) (body : Body Q R A) :=
  Flow.Series.compile (attempt r v args body)

theorem series (live : Live r m w) (ref : Bare w v) (available : Available r m.setter w args)
    (run : Runs sys (many r v args body xs) w () t) :
    Attempts r m v args w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil =>
    cases run
    exact ⟨.nil,Dates.World.refl _⟩
  | cons x xs ih =>
    obtain ⟨u,first,tail⟩ := Flow.Series.cons.mp run
    obtain ⟨self,b,eval,rejected,caught,one,two⟩ := effects live ref first
    have prior := Dates.World.append one two
    obtain ⟨more,three⟩ := ih (live.preserved prior) (ref.keep prior) (available.keep prior) tail
    exact ⟨.next live.loaded eval (available.keep one) rejected caught more,
      Dates.World.append prior three⟩

theorem replay (attempts : Attempts r m v args w xs t) :
    Runs sys (many r v args body xs) w () t := by
  induction attempts with
  | nil => exact .done
  | next before eval available rejected raised _ ih =>
    exact Flow.Series.cons.mpr ⟨_,Runs.bind_iff.mpr
      ⟨_,_,received.mpr eval,Runs.bind_iff.mpr
        ⟨_,_,(bypassed (sys := sys)).mpr rejected _ body,allocated raised⟩⟩,ih⟩

theorem attempts_iff (live : Live r m w) (ref : Bare w v) (available : Available r m.setter w args) :
    Runs sys (many r v args body xs) w () t ↔ Attempts r m v args w xs t :=
  ⟨fun ok => (series live ref available ok).1,replay⟩

theorem arbitrary_body {B : Type} {k : Body Q R B}
    (live : Live r m w) (ref : Bare w v) (available : Available r m.setter w args) :
    Runs sys (many r v args body xs) w () t ↔ Runs sys (many r v args k xs) w () t := by
  rw [attempts_iff live ref available,attempts_iff live ref available]

theorem unchanged_counter (live : Live r m w) (ref : Bare w v)
    (available : Available r m.setter w args) (run : Runs sys (many r v args body xs) w () t) :
    t.heap.extra = w.heap.extra := (series live ref available run).2.1

end JsProof.JSCert.Registered.DateGate
