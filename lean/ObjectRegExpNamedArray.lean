import ObjectRegExpGroupNames

/-! Named captures are ordinary data properties on a fresh
null-prototype object. The array is allocated first. Neither object is
exposed until both are complete, so the array can be built directly
with the next allocation's identity in its groups field. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNames
open Values (Text)
open RegExpCore (Hit array entries materialize AnswerId)
open RegExpUnit (groupsKey)

def attached (proto : ObjectId) (s : Text) (n : Nat) (a : Hit) (j : ObjectId) :=
  (array proto s n a).put groupsKey (.fresh (.object j))

structure Attached (o : Object) (s : Text) (n : Nat) (a : Hit) (j : ObjectId) : Prop where
  group : o.own groupsKey = some (.fresh (.object j))
  length : o.own Assign.lengthKey = some (Arrays.lengthDesc (n+1) true)
  full : o.own RegExpExec.zeroKey = some (.fresh a.full)
  index : o.own RegExpUnit.indexKey = some (.fresh (.primitive (.number (.ofNat a.start.index))))
  input : o.own RegExpUnit.inputKey = some (.fresh (.primitive (.text s)))
  numbered : ∀ i, i < n → o.own (Assign.indexKey (i+1)) = some (.fresh (a.stop.value (i+1)))

theorem attachment (small : n < Arrays.maxLength) (proto : ObjectId) (s : Text)
    (a : Hit) (j : ObjectId) :
    Attached (attached proto s n a j) s n a j := by
  have original := entries small proto s a
  constructor
  · exact Object.own_put ..
  · rw [attached,Object.own_put_other _ (by decide),original.length]
  · rw [attached,Object.own_put_other _ (by decide),original.full]
  · rw [attached,Object.own_put_other _ (by decide),original.index]
  · rw [attached,Object.own_put_other _ (by decide),original.input]
  · intro i lt
    rw [attached,Object.own_put_other _ (RegExpCore.disjoint (Nat.lt_of_le_of_lt lt small)
      (k := groupsKey) rfl),original.numbered i lt]

variable {S : Type}

def build (proto : ObjectId) (s : Text) (ns : Names) (r : Option Hit) (h : Heap S) :
    Outcome S AnswerId :=
  match r with
  | none => (.normal none,h)
  | some a =>
    if hasNames ns then
      let (i,t) := h.allocate (attached proto s ns.length a (h.nodes.length+1))
      (.normal (some i),(t.allocate (groups a.stop ns)).2)
    else materialize proto s ns.length (some a) h

inductive Built (proto : ObjectId) (s : Text) (ns : Names) (h : Heap S) :
    Option Hit → Outcome S AnswerId → Prop where
  | miss : Built proto s ns h none (.normal none,h)
  | anonymous : hasNames ns = false →
      RegExpCore.Materialized proto s ns.length h (some a) out →
      Built proto s ns h (some a) out
  | named : hasNames ns = true →
      h.allocate (attached proto s ns.length a j) = (i,t) →
      t.allocate (groups a.stop ns) = (j,u) → i ≠ j → h.node i = none → t.node j = none →
      u.node i = some (attached proto s ns.length a j) → u.node j = some (groups a.stop ns) →
      Attached (attached proto s ns.length a j) s ns.length a j →
      (groups a.stop ns).prototype = none →
      (∀ name, (groups a.stop ns).own (.string name) =
        (choose a.stop name 1 ns).map Descriptor.fresh) →
      Built proto s ns h (some a) (.normal (some i),u)

theorem next_id (h : Heap S) (x y : Object) :
    ((h.allocate x).2.allocate y).1 = h.nodes.length + 1 := by
  dsimp only [Heap.allocate]
  rw [List.length_append]
  rfl

theorem built_iff {h : Heap S} (small : ns.length < Arrays.maxLength) :
    build proto s ns r h = out ↔ Built proto s ns h r out := by
  constructor
  · intro eq
    subst out
    cases r with
    | none => exact .miss
    | some a =>
      rw [build]
      split
      next yes =>
        let o := attached proto s ns.length a (h.nodes.length+1)
        let g := groups a.stop ns
        have id := next_id h o g
        refine .named yes rfl (Prod.ext id rfl) (Nat.ne_of_lt (Nat.lt_succ_self _))
          (h.allocate_fresh o) ?_ (Heap.allocate_preserves (h.node_allocate o) g) ?_
          (attachment small _ _ _ _) (null_prototype _ _) (property _ _)
        · exact (congrArg (h.allocate o).2.node id.symm).trans (Heap.allocate_fresh ..)
        · exact (congrArg ((h.allocate o).2.allocate g).2.node id.symm).trans
            (Heap.node_allocate ..)
      next no =>
        exact .anonymous (Bool.eq_false_iff.mpr no) ((RegExpCore.materialize_iff small).mp rfl)
  · intro ok
    cases ok with
    | miss => rfl
    | anonymous no done => rw [build,no];exact (RegExpCore.materialize_iff small).mpr done
    | @named a j i t u yes first second =>
      have p := next_id h (attached proto s ns.length a j) (groups a.stop ns)
      rw [first] at p
      dsimp only at p
      rw [second] at p
      dsimp only at p
      rw [build,ite_eq_left yes,← p,first]
      dsimp only
      rw [second]

end JsProof.Objects.RegExpNames

