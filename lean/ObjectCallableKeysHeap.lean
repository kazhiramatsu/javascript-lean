import ObjectCallableKeys

/-!
Execute two computed definitions on a fresh ordinary object using
CreateDataProperty. Reads are ordinary Get operations. No prototype
lookup, inherited setter or later host decision can change the result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.CallableKeys

variable {S : Type} {h t : Heap S} {host : Host} {i j : ObjectId}
  {x y : Value} {proto : Option ObjectId}

structure Filled (h : Heap S) (proto : Option ObjectId) (host : Host)
    (i j : ObjectId) (x y : Value) (t : Heap S) : Prop where
  fresh : h.node h.nodes.length = none
  convertedFirst : Converted host i (host.key i)
  convertedSecond : Converted host j (host.key j)
  steps : ∃ u, Copy.create (h.allocate {prototype := proto}).2 h.nodes.length (host.key i) x =
      some (.normal true,u) ∧
    Copy.create u h.nodes.length (host.key j) y = some (.normal true,t)
  object : t.node h.nodes.length = some (pair proto (host.key i) (host.key j) x y)
  same : t.extra = h.extra
  frame : ∀ a o, h.node a = some o → t.node a = some o

theorem fill (h : Heap S) (proto : Option ObjectId) (host : Host)
    (i j : ObjectId) (x y : Value) : ∃ t, Filled h proto host i j x y t := by
  let empty : Object := {prototype := proto}
  let k := h.nodes.length
  let u := (h.allocate empty).2.setNode k (first proto (host.key i) x)
  let o := pair proto (host.key i) (host.key j) x y
  have start : (h.allocate empty).2.node k = some empty := h.node_allocate empty
  have prev : u.node k = some (first proto (host.key i) x) := Heap.node_setNode start _
  have next : Copy.canCreate (first proto (host.key i) x) (host.key j) = true := by
    by_cases eq : host.key j = host.key i
    · rw [Copy.canCreate,eq,first,Object.own_put]; rfl
    · rw [Copy.canCreate,first,Object.own_put_other _ eq]; rfl
  refine ⟨u.setNode k o,h.allocate_fresh empty,converted host i,converted host j,
    ⟨u,Copy.allowed start rfl x,Copy.allowed prev next y⟩,Heap.node_setNode prev o,rfl,?_⟩
  intro a old hit
  have ne : a ≠ k := Nat.ne_of_lt (Heap.node_lt hit)
  unfold u
  rw [Heap.node_setNode_other _ ne,Heap.node_setNode_other _ ne]
  exact Heap.allocate_preserves hit _

theorem Filled.get (run : Filled h proto host i j x y t) (call : Calls S) :
    Get call t h.nodes.length (host.key i) (.object h.nodes.length) 1
      (.normal (if host.key i = host.key j then y else x),t) ∧
    Get call t h.nodes.length (host.key j) (.object h.nodes.length) 1 (.normal y,t) :=
  ⟨⟨_,.own run.object (first_read ..),Read.data⟩,
   ⟨_,.own run.object (Object.own_put ..),Read.data⟩⟩

theorem Filled.overwritten_iff (run : Filled h proto host i j x y t)
    (diff : x ≠ y) (call : Calls S) :
    (∃ fuel, Get call t h.nodes.length (host.key i) (.object h.nodes.length) fuel (.normal y,t)) ↔
      host.render i = host.render j := by
  have actual := (run.get call).1
  constructor
  · rintro ⟨fuel,read⟩
    by_cases eq : host.key i = host.key j
    · exact Key.string.inj eq
    · rw [ite_eq_right eq] at actual
      exact False.elim (diff (Completion.normal.inj (Prod.mk.inj (actual.deterministic read)).1))
  · intro same
    have eq : host.key i = host.key j := congrArg Key.string same
    rw [ite_eq_left eq] at actual
    exact ⟨1,actual⟩

end JsProof.Objects.CallableKeys
