import Test262BoundNewTargetRealm
import ObjectLineage
import Test262Descriptor

/-! A complete script checks both the stored new.target and the
prototype of the returned object. Only the declaration chain names
and the intrinsic Object may be used as reference observations. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundNewTarget
open Objects
open Objects.BoundForward
open Objects.FunctionDispatch.Dense (provide ordered)

inductive Form where
  | direct
  | reflect (explicitTarget : Option Nat)
  deriving Repr, Lean.ToExpr

structure Code where
  name : Values.Text
  depth : Nat
  invokeDepth : Nat
  form : Form
  observed : Nat
  expectedOwner : Option Nat
  deriving Repr, Lean.ToExpr

def Code.supplied (c : Code) :=
  match c.form with
  | .direct => c.invokeDepth
  | .reflect n => n.getD c.invokeDepth

def Code.checked (c : Code) : Bool :=
  decide (c.invokeDepth ≤ c.depth ∧ c.supplied ≤ c.depth ∧ c.observed ≤ c.depth ∧
    c.expectedOwner.getD 0 ≤ c.depth)

def Code.initial (c : Code) := setup c.name c.depth

def prepare (c : Code) : Option Store :=
  match c.form with
  | .direct => some c.initial
  | .reflect _ => do
    let a ← Arrays.literal (some arrays) []
    let (id,h) := c.initial.allocate a
    let (.normal [],s) ← provide 0 h id | none
    return s

def Ready (c : Code) (t : Store) : Prop :=
  match c.form with
  | .direct => t = c.initial
  | .reflect _ => ∃ a i,
      Arrays.literal (some arrays) [] = some a ∧ c.initial.allocate a = (i,t) ∧
      Arguments.Apply.Listed calls t i []

theorem ready {c : Code} {h : Store} (ok : prepare c = some h) : Ready c h := by
  unfold Ready
  unfold prepare at ok
  cases which : c.form <;> rw [which] at ok
  · exact (Option.some.inj ok).symm
  obtain ⟨a,lit,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,t⟩,listed,hit⟩ := Assign.bind_some_iff.mp more
  cases result with
  | normal xs =>
    cases xs with
    | nil =>
      cases hit
      obtain ⟨rfl,orderedList⟩ := ordered listed calls
      exact ⟨a,_,lit,rfl,orderedList⟩
    | cons => cases hit
  | _ => cases hit

def expected (h : Store) : Option Nat → Option ObjectId
  | none => some root
  | some d => do
    let (.normal (.object id),_) ← get calls h (base+d) BoundProperties.prototypeKey
      (.object (base+d)) h.nodes.length | none
    return id

def Reference (h : Store) (proto : ObjectId) : Option Nat → Prop
  | none => proto = root
  | some d => ∃ s, Get calls h (base+d) BoundProperties.prototypeKey
      (.object (base+d)) h.nodes.length (.normal (.object proto),s)

theorem reference {h : Store} {p : Option Nat} {proto : ObjectId}
    (ok : expected h p = some proto) : Reference h proto p := by
  cases p with
  | none => exact (Option.some.inj ok).symm
  | some d =>
    obtain ⟨⟨tag,s⟩,read,which⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      cases v with
      | object i => cases which; exact ⟨s,Objects.get_iff.mpr read⟩
      | _ => cases which
    | _ => cases which

def run (c : Code) : Option ObjectId := do
  guard c.checked
  let h ← prepare c
  let (.normal i,t) ← Chain.invoke base Chain.empty build c.invokeDepth h [] (base+c.supplied)
    | none
  let some seen := t.extra | none
  guard (seen == base+c.observed)
  let (.normal (.object proto),_) ← Lineage.direct t i | none
  let want ← expected t c.expectedOwner
  guard (proto == want)
  return i

def Verified (c : Code) : Prop :=
  c.checked = true ∧
  ∃ h i t, Ready c h ∧
    Chain.invoke base Chain.empty build c.invokeDepth h [] (base+c.supplied) =
      some (.normal i,t) ∧
    t.extra = some (base+c.observed) ∧
    route c.invokeDepth c.supplied = base+c.observed ∧
    (∃ u, ConstructorRealm.Created (ops h) (base+c.observed) h (.normal i,u) ∧
      t = recordTarget u (base+c.observed)) ∧
    ∃ o proto, t.node i = some o ∧ o.prototype = some proto ∧
      Reference t proto c.expectedOwner

def accepted (c : Code) := (run c).isSome

theorem accepted_sound {c : Code} (yes : accepted c = true) : Verified c := by
  unfold accepted at yes
  cases eq : run c with
  | none => rw [eq] at yes;cases yes
  | some answer =>
    obtain ⟨bounds,next⟩ := DescriptorScripts.guard_then.mp eq
    obtain ⟨h,prepared,call⟩ := Assign.bind_some_iff.mp next
    obtain ⟨⟨result,t⟩,made,checks⟩ := Assign.bind_some_iff.mp call
    cases result with
    | normal i =>
      obtain ⟨stored,initialized⟩ := captured made
      -- Reduce the observation only after obtaining the execution facts.
      dsimp only at checks
      rw [stored] at checks
      obtain ⟨seen,lookup⟩ := DescriptorScripts.guard_then.mp checks
      have chosen := Nat.eq_of_beq_eq_true seen
      rw [chosen] at initialized stored
      refine ⟨bounds,h,i,t,ready prepared,made,stored,chosen,initialized,?_⟩
      obtain ⟨⟨tag,s⟩,direct,rest⟩ := Assign.bind_some_iff.mp lookup
      obtain ⟨o,node,same⟩ := Lineage.direct_iff.mp direct
      cases same
      cases present : o.prototype with
      | none => rw [present] at rest;cases rest
      | some proto =>
        rw [present] at rest
        obtain ⟨want,got,compare⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨matching,_⟩ := DescriptorScripts.guard_then.mp compare
        exact ⟨o,proto,node,present,reference ((Nat.eq_of_beq_eq_true matching).symm ▸ got)⟩
    | _ => cases checks

end JsProof.Test262.BoundNewTarget
