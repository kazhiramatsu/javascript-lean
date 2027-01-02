import JModelProxyNamesRoute

/-! A normal trap execution has one object result, actual indexed
Get observations and a final target proving the key invariants. The
budget bound follows from the reads and applies before enumeration. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyListing
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies (honorsKeys)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Names (API)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named)
open ProxyCommit (Stage stage EndpointAt)
variable {S : Type} {h u t : Heap S} {k : Key} {ks xs ys : List Key}
  {id target owner f : ObjectId} {api : API S}
open Objects.Proxies.KeyList (Obtained)
open ProxyCommit (Checked)

theorem returned {v} :
    Stage (result api target v) h ks t ↔
      ∃ i, v = .object i ∧ Obtained api.read api.budget h i ks t ∧
        Checked target (fun o => honorsKeys o ks) t := by
  cases v with
  | object i =>
    rw [stage,result,next,Runs.bind_iff]
    constructor
    · rintro ⟨out,u,read,check⟩
      cases out with
      | normal vals =>
        obtain ⟨rfl,rfl,yes⟩ := ProxyCommit.checked_iff.mp (stage.mpr check)
        exact ⟨i,rfl,Objects.Proxies.KeyList.read_iff.mp
          ((read_iff api.read api.budget i).mp read),yes⟩
      | _ => cases check
    · rintro ⟨_,eq,seen,yes⟩
      cases eq
      exact ⟨_,_,(read_iff _ _ _).mpr (Objects.Proxies.KeyList.read_iff.mpr seen),
        stage.mp (ProxyCommit.checked_iff.mpr ⟨rfl,rfl,yes⟩)⟩
  | _ =>
    rw [stage]
    exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => (by cases bad)⟩

theorem yielded :
    Stage (trap api f owner target) h ks t ↔
      api.links h target = .ordinary ∧ ∃ i u,
      api.call h f (.object owner) [.object target] = some (.normal (.object i),u) ∧
      Obtained api.read api.budget u i ks t ∧ Checked target (fun o => honorsKeys o ks) t := by
  rw [stage,trap,Runs.read_iff]
  by_cases yes : api.links h target = .ordinary
  · rw [ite_eq_left yes,and_iff_right yes,next,Runs.bind_iff]
    constructor
    · rintro ⟨out,u,called,done⟩
      cases out with
      | normal value =>
        obtain ⟨i,rfl,observed⟩ := returned.mp (stage.mpr done)
        exact ⟨i,u,(atomic _).mp called,observed⟩
      | _ => cases done
    · rintro ⟨i,u,called,observed⟩
      exact ⟨_,_,(atomic _).mpr called,stage.mp (returned.mpr ⟨i,rfl,observed⟩)⟩
  · rw [ite_eq_right yes]
    exact ⟨fun no => (by cases no),fun no => (yes no.1).elim⟩

theorem unique (done : Stage (trap api f owner target) h ks t) : ks.Nodup := by
  obtain ⟨_,_,_,_,_,o,_,yes⟩ := yielded.mp done
  exact ((Objects.Proxies.honorsKeys_iff o ks).mp yes).1

theorem measured (done : Stage (trap api f owner target) h ks t) :
    ∃ i u vs, api.call h f (.object owner) [.object target] = some (.normal (.object i),u) ∧
      vs.length ≤ api.budget ∧ List.mapM Objects.Proxies.KeyList.key vs = some ks ∧
      ∃ v, Objects.FunctionDispatch.Effects.Measured
        (Objects.Proxies.KeyList.checked api.read) u i vs.length v := by
  obtain ⟨_,i,u,called,⟨vs,rows,eq⟩,_⟩ := yielded.mp done
  exact ⟨i,u,vs,called,rows.measured.1,eq,rows.measured.2⟩

end JsProof.JSCert.Registered.ProxyListing
