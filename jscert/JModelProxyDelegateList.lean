import JModelProxyDelegateEntry

/-! The same dense argument list creation and extraction is used by
Reflect.apply and Reflect.construct. A frame retains both heaps. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
open Objects.ArrayCallback.Dense (base)
open Objects.Proxies.Forward (reflectApply arguments)

def Placement (h : Memory) (args : List V) (id : ObjectId) (t : Memory) :=
  args.length ≤ Objects.Arrays.maxLength ∧ listSite h arrayProto args = (id,t) ∧
  Arguments h arrayProto args id t ∧
  Objects.FunctionDispatch.Effects.Collected (base inert) t id args.length args t

theorem placed : Placement h args i t ↔ place h args = some (i,t) := by
  unfold place
  constructor
  · rintro ⟨small,same,_⟩
    rw [guard,ite_eq_left small,same];rfl
  · intro run
    by_cases small : args.length ≤ Objects.Arrays.maxLength
    · rw [guard,ite_eq_left small] at run
      have site := Option.some.inj (show some (listSite h arrayProto args) = some (i,t) from run)
      have dense := arguments h arrayProto args small
      rw [site] at dense
      exact ⟨small,site,dense,Objects.FunctionDispatch.DenseApply.collected inert dense.2.1 small⟩
    · rw [guard,ite_eq_right small] at run
      cases run

def Reflected (body : Call State) (self : V) (args : List V)
    (h : Memory) (v : V) (t : Memory) :=
  ∃ id u, Placement h args id u ∧ Applied body self args u v t

theorem reflects : Reflected body self args h v t ↔
    reflect body h self args = some (.normal v,t) := by
  unfold reflect
  constructor
  · rintro ⟨id,u,site,run⟩
    refine repack (placed.mp site) ?_
    dsimp only
    rw [reflectApply (m:=directCall body) (fuel:=3) (eligible:=active) (i:=outerId)
      inert self rfl site.2.2.1.2.1 site.1]
    exact applied.mp run
  · intro run
    obtain ⟨⟨id,u⟩,site,done⟩ := unpack run
    have alloc := placed.mpr site
    dsimp only at done
    rw [reflectApply (m:=directCall body) (fuel:=3) (eligible:=active) (i:=outerId)
      inert self rfl alloc.2.2.1.2.1 alloc.1] at done
    exact ⟨id,u,alloc,applied.mpr done⟩

end JsProof.JSCert.Registered.ProxyDelegated
