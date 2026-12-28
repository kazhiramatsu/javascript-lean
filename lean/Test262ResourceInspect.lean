import Test262ResourceInspectModel

/-! Model the pinned helper's destructive tests. The accessor path
checks enumerability and deletes the accessor without invoking it.
Writable slots are restored before the deletion probe. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceInspect
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key)
open ResourcePromise (World)

def Probe (p : Program) (h : World) (d : Descriptor) : Prop :=
  let i := p.part.holder
  let k := p.part.attr p.k
  let trial := p.part.proposed
  match d with
  | .data v w false true => ∃ t, Properties.Probed (calls p.k) h i k v trial w t
  | .data v false false false => Constants.FrozenProbe (calls p.k) h i k v trial
  | .accessor .. => d = accessor ∧ ¬ Properties.Enumerates h i k ∧
      ∃ t o, Properties.delete h i k = some (.normal true,t) ∧ t.node i = some o ∧ o.own k = none
  | _ => False

theorem hidden {h : World} {i o k} (node : h.node i = some o) (own : o.own k = some accessor) :
    ¬ Properties.Enumerates h i k := by
  intro observed
  cases observed with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases visible
  | parent found absent =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at absent
    cases absent

theorem observed {p : Program} {h : World} {d}
    (slot : p.part.entry p.k h = some d) (ok : accepts p h d = true) :
    Probe p h d := by
  obtain ⟨o,node,own⟩ := Assign.bind_some_iff.mp slot
  cases d with
  | data v w e c =>
    cases e with
    | true => cases ok
    | false =>
      have fields := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      have diff := fields.2.2.2.1
      cases c with
      | true => exact Properties.probed _ node own diff
      | false =>
        have nw := fields.2.2.1 rfl
        subst w
        exact Constants.frozen_probe _ node own diff
  | accessor g s e c =>
    have eq := (of_decide_eq_true ok).1
    change Descriptor.accessor g s e c = accessor at eq
    change o.own (p.part.attr p.k) = some _ at own
    rw [eq] at own
    rw [eq]
    exact ⟨rfl,hidden node own,_,_,Properties.delete_present node own rfl⟩

def Verified (p : Program) :=
  ∃ h d, inspect p.k (realm p.k) p.part = some h ∧ p.part.entry p.k h = some d ∧
    accepts p h d = true ∧ Probe p h d

theorem verified {p : Program} : check p = true ↔ Verified p := by
  constructor
  · intro ok
    cases ih : inspect p.k (realm p.k) p.part with
    | none => rw [check,ih] at ok; cases ok
    | some h =>
      cases slot : p.part.entry p.k h with
      | none => rw [check,ih] at ok; simp only [slot] at ok; cases ok
      | some d =>
        rw [check,ih] at ok
        change (p.part.entry p.k h).any _ = true at ok
        rw [slot] at ok
        exact ⟨h,d,ih,slot,ok,observed slot ok⟩
  · rintro ⟨h,d,ih,slot,ok,_⟩
    rw [check,ih]
    change (p.part.entry p.k h).any _ = true
    rw [slot]; exact ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified.mp ok⟩

end JsProof.Test262.ResourceInspect
