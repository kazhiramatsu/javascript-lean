import JSiteTypedState

/-!
Preallocation may reject an unknown name. Once the lookup is clean
its result is a location. No assumption that the location is allocated
in an arbitrary state is made here.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem preAddress (k : String) : Stable .t_prealloc (pre k) := by
  have lookup (i n : Nat) : Stable .t_prealloc (if i < n then loc i else .fault k) := by
    split
    · exact fun _ => ⟨_,rfl⟩
    · exact fault _ _
  exact lookup (preNames.idxOf k) preNames.length

attribute [local irreducible] JsProof.JSCert.Concrete.pre

theorem preset {k : String} (routeOk : route k 0 = some (k,0,"pre")) :
    Produces k [] .t_prealloc := by
  intro _ args
  cases args
  unfold route at routeOk
  simpa [op,routeOk] using preAddress k

theorem computedAddress {k n : String} {x : T} (eq : compute {} k [x] = some (pre n)) :
    Stable .t_prealloc ((compute {} k [x]).getD (.fault k)) := by
  rw [eq]
  exact preAddress n

theorem errorAddress : Produces "prealloc_native_error" [.t_native_error] .t_prealloc :=
  unary r405 fun x _ _ => computedAddress (n:="prealloc_" ++ x.tag) rfl

theorem errorProto : Produces "prealloc_native_error_proto" [.t_native_error] .t_prealloc :=
  unary r406 fun x _ _ => computedAddress (n:="prealloc_native_error_proto_" ++ (x.tag.drop 13).toString) rfl

theorem fromEnv {l b} (row : EnvEntry (envObj l b)) : Address l := by
  have extract {x} (entry : EnvEntry x) (eq : x = envObj l b) : Address l := by
    cases entry with
    | rejected => cases eq
    | decl => simp [envDecl,envObj] at eq
    | object _ _ h =>
      obtain ⟨rfl,_⟩ := List.cons.inj (T.node.inj eq).2
      exact h
  exact extract row rfl

end JsProof.JSCert.Typed.Stored
