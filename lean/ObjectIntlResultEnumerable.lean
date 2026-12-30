import ObjectIntlResultTable

/-!
Enumerable own string keys in a dictionary of enumerable data properties. Key order and descriptor reads use the ordinary Object.keys machine. A successful extraction allocates the array and preserves the source dictionary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text)
variable {ks : Names}

theorem keep (fill : Payload) (k : Text) {o : Object}
    (ok : o.own (.string k) = some (.fresh (fill k))) :
    (write fill o ks).own (.string k) = some (.fresh (fill k)) := by
  induction ks generalizing o with
  | nil => exact ok
  | cons key ks ih =>
    rw [write]
    apply ih
    by_cases eq : k = key
    · cases eq;exact Object.own_put ..
    · rw [Object.own_put_other _ (show Key.string k ≠ .string key from fun e => eq (Key.string.inj e))]
      exact ok

theorem own {k : Text} (mem : k ∈ ks) (fill : Payload) :
    (result fill ks).own (.string k) = some (.fresh (fill k)) := by
  have step (o : Object) : (write fill o ks).own (.string k) = some (.fresh (fill k)) := by
    induction mem generalizing o with
    | head => rw [write];exact keep fill _ (Object.own_put ..)
    | tail _ _ ih => exact ih _
  exact step _

theorem Good.enumerated (ok : Good ks) (fill : Payload) :
    (result fill ks).ownKeys.filterMap (Enumerate.visible (result fill ks)) = ks.map Enumerate.spelling := by
  rw [ok.keys]
  have walk {names : Names} (sub : ∀ k ∈ names, k ∈ ks) :
      (names.map Key.string).filterMap (Enumerate.visible (result fill ks)) =
        names.map Enumerate.spelling := by
    induction names with
    | nil => rfl
    | cons k later ih =>
      have yes : Enumerate.visible (result fill ks) (.string k) = some (Enumerate.spelling k) := by
        rw [Enumerate.visible,own (sub k (.head _))]
        rfl
      rw [List.map_cons,List.filterMap_cons,yes,ih (fun i h => sub i (.tail _ h))]
      rfl
  exact walk (fun _ h => h)

open Enumerate (Enumerates Created ordinary)

theorem Good.visible {S : Type} {h : Heap S} {i : ObjectId} {fill : Payload}
    (ok : Good ks) (node : h.node i = some (result fill ks))
    (factory : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S) :
    ∃ out j, Enumerates (Enumerate.ordinary factory call box) h (.enumerable .keys) (.object i) out ∧
      out.result = .normal j ∧ Created factory h (ks.map Enumerate.spelling) j out.heap := by
  have small : (ks.map Enumerate.spelling).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact ok.fits
  obtain ⟨j,t,built⟩ := Enumerate.create_small factory h small
  let keys := (result fill ks).ownKeys
  let events := Enumerate.Event.effect (.keys i (.normal keys)) ::
    Enumerate.queries (result fill ks) i keys
  refine ⟨⟨.normal j,t,events ++ [.array (ks.map Enumerate.spelling) j]⟩,j,
    Enumerate.run_iff.mp ?_,rfl,Enumerate.created built⟩
  rw [Enumerate.keys node,ok.enumerated,Enumerate.observed,built]
  rfl

end JsProof.Objects.Intl.ResultTable
