import Test262IteratorConsumer
import Test262IteratorProxyValueRealm

/-! A methods array is a dense array of freshly allocated arrows.
Enumeration uses the indexed iterator rules, including the terminal
step. Method identity and the matching argument are retained together. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLazy
open Objects
open IteratorTrace (Memory arrayProto)
open GeneratorMeta (V guarded)
open Iteration.Indexed (plain collect start Collected)
open IteratorPass (layout)
open IteratorPlan (Apply)

def install (h : Memory) : List Apply → List V × Memory
  | [] => ([],h)
  | _ :: qs =>
    let (j,t) := h.allocate IteratorShape.ordinaryFunction
    let (ids,u) := install t qs
    (.object j :: ids,u)

inductive Installed : Memory → List Apply → List V → Memory → Prop where
  | nil : Installed h [] [] h
  | cons : h.allocate IteratorShape.ordinaryFunction = (j,t) →
      Installed t qs ids u → Installed h (q::qs) (.object j::ids) u

theorem installed {h qs ids u} (made : install h qs = (ids,u)) :
    Installed h qs ids u := by
  induction qs generalizing h ids with
  | nil => cases made; exact .nil
  | cons q qs ih =>
    rw [install] at made
    cases first : h.allocate IteratorShape.ordinaryFunction with
    | mk j t =>
      cases rest : install t qs with
      | mk vs z =>
        rw [first] at made
        dsimp only at made
        rw [rest] at made
        cases made
        exact .cons first (ih rest)

def select (h : Memory) (ids : List V) : Option Memory := do
  let a ← Arrays.literal (some arrayProto) (ids.map some)
  let (i,t) := h.allocate a
  let (vs,_) ← collect (plain layout) (ids.length+1) (start t i .value)
  guard (decide (ids = vs))
  return t

def Selected (h : Memory) (ids : List V) (t : Memory) :=
  ∃ a i z, Arrays.literal (some arrayProto) (ids.map some) = some a ∧
    h.allocate a = (i,t) ∧ Collected (plain layout) (start t i .value) ids z

theorem selected {h ids t} (ok : select h ids = some t) : Selected h ids t := by
  obtain ⟨a,literal,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,z⟩,ran,tail⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,same,eq⟩ := Assign.bind_some_iff.mp tail
  have e := of_decide_eq_true (guarded same)
  cases eq
  rw [← e] at ran
  exact ⟨a,_,z,literal,rfl,(Iteration.Indexed.collected ran).1⟩

def methods (h : Memory) (qs : List Apply) : Option Memory :=
  let (ids,t) := install h qs
  select t ids

def Methods (h : Memory) (qs : List Apply) (t : Memory) :=
  ∃ ids u, Installed h qs ids u ∧ Selected u ids t

theorem prepared {h qs t} (ok : methods h qs = some t) : Methods h qs t := by
  rw [methods] at ok
  cases e : install h qs with
  | mk ids u =>
    rw [e] at ok
    exact ⟨ids,u,installed e,selected ok⟩

end JsProof.Test262.IteratorLazy
