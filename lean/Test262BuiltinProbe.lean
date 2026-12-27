import Test262PropertySites
import Test262ConstantProbe

/-! Common propertyHelper.js effects for built-in data and accessor
properties. The ordinary method and frozen-property contracts are shared
with the existing probes. The accessor path observes the descriptor and
deletes the property without evaluating a getter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BuiltinProbe
open Objects

inductive Cell where
  | data (site : Properties.Site) (fn : ObjectId)
  | fixed (ref : ObjectId)
  | accessor (getter : ObjectId)
  deriving Repr, Lean.ToExpr

def Cell.descriptor : Cell → Descriptor
  | .data site fn => site.descriptor fn
  | .fixed ref => .data (.object ref) false false false
  | .accessor getter => .accessor (some getter) none false true

def Cell.allowed : Cell → Bool
  | .data site _ => decide (site.entry.length ≤ 2^53)
  | _ => true

inductive Expectation where
  | data (value : Option Objects.Value) (writable enumerable configurable : Bool)
  | hiddenConfigurable
  deriving Repr, Lean.ToExpr

def agrees : Expectation → Descriptor → Bool
  | .data expected w e c,.data observed x y z =>
    decide (w = x ∧ e = y ∧ c = z) &&
      (match expected with
      | none => true
      | some value => Properties.same observed value)
  | .hiddenConfigurable,.accessor _ _ enumerable configurable =>
    !enumerable && configurable
  | .hiddenConfigurable,.data .. => false
  | .data ..,.accessor .. => false

inductive Matches : Expectation → Descriptor → Prop where
  | data : (expected = none ∨ expected = some observed) →
      Matches (.data expected w e c) (.data observed w e c)
  | hiddenConfigurable : Matches .hiddenConfigurable (.accessor getter setter false true)

theorem agrees_iff {e : Expectation} {d : Descriptor} :
    agrees e d = true ↔ Matches e d := by
  constructor
  · intro yes
    cases e with
    | data expected w enumerable c =>
      cases d with
      | accessor => cases yes
      | data value a b k =>
        unfold agrees at yes
        rw [Bool.and_eq_true] at yes
        obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true yes.1
        cases expected with
        | none => exact .data (.inl rfl)
        | some u =>
          have eq := (Properties.same_iff value u).mp yes.2
          exact .data (.inr (congrArg some eq.symm))
    | hiddenConfigurable =>
      cases d with
      | data => cases yes
      | accessor g s visible config =>
        cases visible <;> cases config <;> first | exact .hiddenConfigurable | cases yes
  · intro ok
    cases ok with
    | data same =>
      unfold agrees
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true ⟨rfl,rfl,rfl⟩,?_⟩
      cases same with
      | inl no => rw [no]
      | inr matched => rw [matched];exact (Properties.same_iff _ _).mpr rfl
    | hiddenConfigurable => rfl

structure Place where
  holder : ObjectId
  key : Key
  cell : Cell
  deriving Repr, Lean.ToExpr

def AccessorProbe {S : Type} (h : Heap S) (i : ObjectId) (key : Key) (get : ObjectId) : Prop :=
  ∃ original after final, h.node i = some original ∧
    original.own key = some (.accessor (some get) none false true) ∧
    ¬ Properties.Enumerates h i key ∧
    Properties.delete h i key = some (.normal true,after) ∧
    after.node i = some final ∧ final.own key = none

variable {S : Type} {h : Heap S} {i : ObjectId} {key : Key} {get : ObjectId}
  {o : Object} {p : Place}

theorem accessor_probe (node : h.node i = some o)
    (own : o.own key = some (.accessor (some get) none false true)) :
    AccessorProbe h i key get := by
  obtain ⟨deleted,after,absent⟩ := Properties.delete_present node own rfl
  refine ⟨_,_,_,node,own,?_,deleted,after,absent⟩
  intro visible
  cases visible with
  | own found hit enumerable =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases enumerable
  | parent found missing =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at missing
    cases missing

def Place.effect (p : Place) (call : Calls S) (h : Heap S) : Prop :=
  match p.cell with
  | .data site fn =>
    ∃ after, Properties.Probed call h p.holder p.key (site.original fn) site.trial site.writable after
  | .fixed ref =>
    Constants.FrozenProbe call h p.holder p.key (.object ref)
      (.primitive (.text ((bytes "unlikelyValue").map Char.toNat)))
  | .accessor getter => AccessorProbe h p.holder p.key getter

def Place.Executes (p : Place) : Prop :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (o : Object),
    h.node p.holder = some o → o.own p.key = some p.cell.descriptor → p.effect call h

theorem executes (safe : p.cell.allowed = true) : p.Executes := by
  intro S call heap obj node own
  rw [Place.effect]
  cases cell : p.cell with
  | data site fn =>
    rw [cell] at own safe
    exact Properties.probed call node own (site.distinct fn (of_decide_eq_true safe))
  | fixed ref =>
    rw [cell] at own
    exact Constants.frozen_probe call node own (fun bad => by cases bad)
  | accessor getter =>
    rw [cell] at own
    exact accessor_probe node own

-- A finite heap attests that the local precondition is realizable at
-- the specified holder address. Other objects are unconstrained by the
-- universal effect theorem.
def Place.sample (p : Place) : Heap Unit :=
  let h : Heap Unit := ⟨List.replicate p.holder {},()⟩
  (h.allocate (({} : Object).put p.key p.cell.descriptor)).2

theorem Place.Executes.realized (ok : p.Executes) (call : Calls Unit) :
    p.effect call p.sample := by
  let initial : Heap Unit := ⟨List.replicate p.holder {},()⟩
  let obj := ({} : Object).put p.key p.cell.descriptor
  have atHolder : (initial.allocate obj).1 = p.holder := List.length_replicate
  have node := Heap.node_allocate initial obj
  rw [atHolder] at node
  exact ok Unit call _ obj node (Object.own_put _ _ _)

end JsProof.Test262.BuiltinProbe
