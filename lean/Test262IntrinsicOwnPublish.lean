import Test262IntrinsicOwnMaterialize

/-!
The Script result binding has a real own global property. Use ordinary [[Set]]
to initialize the optional alias and to publish the descriptor object. Separate
those writes from the allocation frame, including when the holder is the global.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {S : Type} {h t u : Heap S} {i gl j : ObjectId} {k q : Key} {v : V}
  {d : Descriptor} {o : Object}

def HasSlot (h : Heap S) (i : ObjectId) (k : Key) (d : Descriptor) : Prop :=
  ∃ o, h.node i = some o ∧ o.own k = some d

def slot (v : V) : Descriptor := .data v true true false

theorem HasSlot.read {w e c} (hit : HasSlot h i k (.data v w e c)) : Reads h i k v := by
  obtain ⟨_,node,own⟩ := hit
  exact reads node own

theorem HasSlot.after_alloc {proto d'} (hit : HasSlot h i k d)
    (fresh : Fresh h t proto j d') : HasSlot t i k d := by
  obtain ⟨o,node,own⟩ := hit
  exact ⟨o,fresh.preserves node,own⟩

structure Published (h t : Heap S) (gl : ObjectId) (k : Key) (v : V) : Prop where
  writes : ∀ call, Objects.Set call h gl k v (.object gl) 1 (.normal true,t)
  ready : HasSlot t gl k (slot v)
  frame : ∀ {i o}, i ≠ gl → h.node i = some o → t.node i = some o
  retained : ∀ {i q d}, q ≠ k → HasSlot h i q d → HasSlot t i q d
  extra : t.extra = h.extra

theorem publish (declared : HasSlot h gl k (slot .undef)) (v : V) :
    ∃ t, Published h t gl k v := by
  obtain ⟨obj,node,own⟩ := declared
  let after := obj.put k (slot v)
  have here : (h.setNode gl after).node gl = some after := Heap.node_setNode node after
  refine ⟨h.setNode gl after,?_,⟨after,here,Object.own_put obj k (slot v)⟩,?_,?_,rfl⟩
  · intro call
    exact ⟨_,Search.own node own,Objects.Write.data (WriteData.replace node own)⟩
  · intro j old ne seen
    rw [Heap.node_setNode_other _ ne,seen]
  · rintro j q d diff ⟨old,seen,hit⟩
    by_cases same : j = gl
    · subst j
      have eq := Option.some.inj (seen.symm.trans node)
      subst old
      exact ⟨after,here,(obj.own_put_other diff (slot v)).trans hit⟩
    · exact ⟨old,(Heap.node_setNode_other h same after).trans seen,hit⟩

def Program.localKey (p : Program) := key p.binding

def Program.aliasKey (p : Program) := p.globalAlias.map key

def Program.separate (p : Program) : Bool :=
  decide (p.site.key ≠ p.localKey) &&
  match p.aliasKey with
  | none => true
  | some a => decide (a ≠ p.localKey) && decide (p.site.key ≠ a)

def Declared (p : Program) (h : Heap S) (gl : ObjectId) : Prop :=
  HasSlot h gl p.localKey (slot .undef) ∧
    ∀ a, p.aliasKey = some a → HasSlot h gl a (slot .undef)

def Aliased (p : Program) (h t : Heap S) (gl : ObjectId) : Prop :=
  match p.aliasKey with
  | none => t = h
  | some a => Published h t gl a (.object gl)

def Available (p : Program) (h : Heap S) (gl : ObjectId) : Prop :=
  ∀ a, p.aliasKey = some a → HasSlot h gl a (slot (.object gl))

variable {p : Program}

theorem alias_binding (separate : p.separate = true) (vars : Declared p h gl)
    (own : HasSlot h i p.site.key d) :
    ∃ t, Aliased p h t gl ∧ Available p t gl ∧ HasSlot t gl p.localKey (slot .undef) ∧
      HasSlot t i p.site.key d := by
  rw [Program.separate,Bool.and_eq_true] at separate
  cases alias : p.aliasKey with
  | none =>
    refine ⟨h,by rw [Aliased,alias],?_,vars.1,own⟩
    intro a eq; rw [alias] at eq; cases eq
  | some a =>
    obtain ⟨t,set⟩ := publish (vars.2 a alias) (.object gl)
    rw [alias] at separate
    have diff := Bool.and_eq_true_iff.mp separate.2
    refine ⟨t,by rw [Aliased,alias]; exact set,?_,
      set.retained (Ne.symm (of_decide_eq_true diff.1)) vars.1,
      set.retained (of_decide_eq_true diff.2) own⟩
    intro k eq
    rw [alias] at eq
    cases eq
    exact set.ready

theorem Available.post {proto : ObjectId} (separate : p.separate = true)
    (avail : Available p h gl) (fresh : Fresh h t proto j d)
    (pub : Published t u gl p.localKey (.object j)) : Available p u gl := by
  intro a alias
  rw [Program.separate,Bool.and_eq_true,alias] at separate
  exact pub.retained (of_decide_eq_true (Bool.and_eq_true_iff.mp separate.2).1)
    ((avail a alias).after_alloc fresh)
end JsProof.Test262.IntrinsicOwn
