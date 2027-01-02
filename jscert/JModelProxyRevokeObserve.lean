import JModelProxyCallReads
import Test262ProxyRevokeCheck

/-! Error identity uses the concrete constructor inherited by the
newly allocated exception, and the constructor read from the
specified global. These ordinary reads leave the heap untouched. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyRevocation
open Objects (Heap ObjectId Key Outcome)
open Objects.Proxies.Forward.Revocation (Store State release revoke)
open Flow (Runs)
open Flow.Linear (effect sequence runs_iff expansion)
open ProxyTransit (V named)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert innerId targetId handlerId resultId otherId)
open Test262.GeneratorMeta (key unpack repack)
open Test262.ProxyRevoke
variable {h t : Store} {i : ObjectId} {v : V} {k : String}

def Loaded (h : Store) (i : ObjectId) (k : String) (v : V) :=
  Stage (ProxyTransit.get inert (key k) (.object i) i) h v h

theorem loaded : Loaded h i k v ↔ read h i k = some v := by
  constructor
  · intro hit
    exact repack ((ProxyTransit.get_iff _ _ _ _).mp (stage.mp hit)) rfl
  · intro done
    obtain ⟨⟨status,u⟩,found,rest⟩ := unpack done
    cases status with
    | normal x =>
      cases rest
      have ran := (ProxyTransit.get_iff inert (key k) (.object i) i).mpr found
      cases ProxyTransit.get_fixed (fun _ _ _ _ => rfl) _ _ _ ran
      exact stage.mpr ran
    | _ => cases rest

def Allocate (r : Home) : Flow.Linear.Code Store ObjectId :=
  .read fun h =>
    let (id,t) := h.allocate {prototype := some r.prototype}
    .write t (.done id)

def Same (h : Store) (r expected : Home) :=
  ∃ i t x y, Runs Flow.Linear.machine (Allocate r) h i t ∧
    h.node i = none ∧ t.node i = some {prototype := some r.prototype} ∧
    Loaded t i "constructor" x ∧ Loaded t expected.global "TypeError" y ∧
    Test262.Properties.same x y = true

theorem allocated {r} : Runs Flow.Linear.machine (Allocate r) h i t ↔
    makeError h r = (i,t) := by
  rw [runs_iff]
  exact Option.some.injEq _ _ |> Iff.of_eq

theorem same {r expected} : Same h r expected ↔ matchesError h r expected = true := by
  unfold matchesError
  constructor
  · rintro ⟨id,u,x,y,created,_,_,left,right,valid⟩
    rw [allocated.mp created]
    dsimp only
    rw [loaded.mp left,loaded.mp right]
    exact valid
  · intro ok
    have fresh := h.allocate_fresh ({prototype := some r.prototype} : Objects.Object)
    have created := h.node_allocate ({prototype := some r.prototype} : Objects.Object)
    cases mark : makeError h r with
    | mk id u =>
      rw [mark] at ok
      dsimp only at ok
      cases left : read u id "constructor" <;> rw [left] at ok
      · cases ok
      cases right : read u expected.global "TypeError" <;> rw [right] at ok
      · cases ok
      unfold makeError at mark
      rw [mark] at fresh created
      exact ⟨_,_,_,_,allocated.mpr mark,fresh,created,loaded.mpr left,loaded.mpr right,ok⟩

theorem from_home {r expected} : Same post r expected ↔ r = expected :=
  same.trans (post_error _ _)

end JsProof.JSCert.Registered.ProxyRevocation
