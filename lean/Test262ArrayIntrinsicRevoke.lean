import Test262ArrayIntrinsicProxy

/-!
The local revoker and proxy refer to the same identity. Entering the
source getter leaves an explicit callback record. When enabled the
revoker has run before Reflect.get and has no this argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary callback call)
open Iteration

theorem revoked {h i t} (ok : revoke h i = some t) :
    ∃ f, ObjectTag.lookup h "revoke" = some (.object f) ∧
      callback h f = some (.revoke i) ∧
      t = ObjectTag.revoke (record h (.callback f .undef [])) i ∧
      link t i = .revoked := by
  obtain ⟨handle,got,ok⟩ := unpack ok
  cases handle with
  | object f =>
    dsimp only at ok
    cases found : callback h f with
    | none => rw [found] at ok;cases ok
    | some k =>
      rw [found] at ok
      cases k with
      | revoke j =>
        obtain ⟨_,same,done⟩ := unpack ok
        cases of_decide_eq_true (guarded same)
        cases done
        refine ⟨f,got,found,rfl,?_⟩
        rw [ObjectTag.revoke]
        split
        next dead => rw [link,ite_eq_left dead]
        next =>
          rw [link]
          apply ite_eq_left
          change (i :: h.extra.revoked).contains i = true
          have yes : (i == i) = true := Nat.beq_refl i
          rw [List.contains_cons,yes];rfl
      | _ => cases ok
  | _ => cases ok

theorem entered {h f u target k r t}
    (marker : callback h f = some (.selfRevoke "revoke")) (ok : enter h f u target k r = some t) :
    ∃ i b, r = .object i ∧ ObjectTag.lookup h "proxyTarget" = some (.object target) ∧
      ObjectTag.lookup h "proxy" = some r ∧
      let next := record h (.callback f (.object u) [.object target,ObjectTag.keyValue k,r])
      ObjectTag.lookup next "revokeOnGet" = some (flag b) ∧
      (b = false → t = next) ∧
      (b = true → revoke next i = some t ∧ link t i = .revoked) := by
  cases r with
  | object i =>
    rw [enter,marker] at ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨original,same⟩ := of_decide_eq_true (guarded found)
    obtain ⟨v,enabled,ok⟩ := unpack ok
    cases v with
    | primitive d =>
      cases d with
      | flag b =>
        refine ⟨i,b,rfl,original,same,enabled,?_,?_⟩
        · rintro rfl;cases ok;rfl
        · rintro rfl
          refine ⟨ok,?_⟩
          obtain ⟨_,_,_,_,dead⟩ := revoked ok
          exact dead
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayIntrinsic
