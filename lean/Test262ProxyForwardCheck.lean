import Test262ProxyForwardRun

/-!
A certificate includes a derivation of the selected function,
receiver and target, the fresh argument array and a normal run.
The latter separately checks each assertion of the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyForward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
def selector (src : Source) : Forward.Lookup State :=
  if src.build then (machine src).getConstruct else (machine src).getApply

def selected (src : Source) : Bool :=
  match Forward.route links (selector src) 3 (beginCall src) src.proxy with
  | some (.normal e,_) => decide (e = .trap trapId handlerId targetId)
  | _ => false

def Selected (src : Source) : Prop :=
  ∃ (cost : Nat) (h : Memory), cost ≤ 3 ∧
    Forward.Reaches links (selector src) (beginCall src) src.proxy cost
      (.normal (.trap trapId handlerId targetId),h) ∧
    let arr := Forward.listSite h arrayProto src.args
    Forward.Arguments h arrayProto src.args arr.1 arr.2

theorem selected_sound {src} (ok : selected src = true) : Selected src := by
  rw [selected] at ok
  split at ok
  next e h found =>
    have same : e = .trap trapId handlerId targetId := of_decide_eq_true ok
    cases same
    obtain ⟨cost,bound,path⟩ := Forward.route_iff.mp found
    refine ⟨cost,h,bound,path,Forward.arguments _ _ _ ?_⟩
    cases src <;> exact Nat.le_trans (show _ ≤ 2 from by first | exact Nat.zero_le _ | exact Nat.le_refl _) (by decide)
  · contradiction

def verify (p : Program) : Bool :=
  selected p.source && match run p.source with
  | some (.normal v,h) =>
    match project p.source v h with
    | some x => agrees p x h
    | _ => false
  | _ => false

def Passed (p : Program) : Prop :=
  Selected p.source ∧ ∃ v h, run p.source = some (.normal v,h) ∧
    project p.source v h = some p.expected ∧ h.extra.entered = true ∧
    h.extra.calledTarget = false ∧
    (∀ n, p.count = some n → h.extra.count = num n) ∧
    (∀ saved, p.saved = some saved → h.extra.capture = saved)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨selected_sound ok.1,?_⟩
  have done := ok.2
  split at done
  next v h ran =>
    split at done
    next x observed =>
      rw [agrees,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at done
      have eq := (Properties.same_iff _ _).mp done.1.1.1.1
      rw [eq] at observed
      have bypass : h.extra.calledTarget = false := by
        have pass := done.1.1.2
        cases bit : h.extra.calledTarget with
        | false => rfl
        | true => rw [bit] at pass;cases pass
      refine ⟨v,h,ran,observed,done.1.1.1.2,bypass,?_,?_⟩
      · intro n hit
        have c := done.1.2
        rw [hit] at c
        exact (Properties.same_iff _ _).mp c
      · intro y hit
        have c := done.2
        rw [hit] at c
        exact (Properties.same_iff _ _).mp c
    · contradiction
  · contradiction

end JsProof.Test262.ProxyForward
