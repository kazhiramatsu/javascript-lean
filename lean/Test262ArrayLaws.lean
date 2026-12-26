import Test262ArrayStep

/-! Allocation, key lookup and prototype-chain laws for the closed
Array script realm. The constructor result is coupled to the independent
Constructs relation. Normal lookups use the ordinary [[Get]] relation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScripts
open Objects Values

variable {h final : Realm} {i j : ObjectId} {o : Object} {k : Key} {v : V}
  {args : List Atom} {items : List (Option Atom)} {ctor : Bool}

theorem allocate_fresh (h : Realm) (o : Object) :
    ∃ i, (allocate h o).1 = .object i ∧ h.node i = none ∧
      (allocate h o).2.node i = some o ∧ isArray (allocate h o).2 i = true ∧
      ∀ j old, h.node j = some old → (allocate h o).2.node j = some old := by
  refine ⟨h.nodes.length,rfl,h.allocate_fresh o,h.node_allocate o,?_,
    fun _ _ old => Heap.allocate_preserves old o⟩
  change (h.nodes.length :: h.extra.arrays).contains h.nodes.length = true
  rw [List.contains_cons]
  rw [Bool.or_eq_true]
  exact Or.inl (Nat.beq_refl _)

theorem box_distinct (h : Realm) (a b : Datum) :
    (box h a).1 ≠ (box (box h a).2 b).1 := by
  change Objects.Value.object h.nodes.length ≠ Objects.Value.object (h.nodes ++ [({} : Object)]).length
  rw [List.length_append,List.length_cons,List.length_nil]
  exact fun same => Nat.ne_of_lt (Nat.lt_succ_self _) (Objects.Value.object.inj same)

theorem direct_forms (h : Realm) (args : List Atom) :
    (Base.invoke true args).eval h = (Base.invoke false args).eval h := rfl

theorem invoke_iff :
    (Base.invoke ctor args).eval h = some (v,final) ↔
      ∃ vs next o, arguments h args = some (vs,next) ∧
        Arrays.Constructs (some arrayProto) vs (some o) ∧ allocate next o = (v,final) := by
  rw [Base.eval]
  constructor
  · intro ok
    obtain ⟨⟨vs,next⟩,found,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,created,done⟩ := Assign.bind_some_iff.mp tail
    exact ⟨vs,next,o,found,Arrays.construct_iff.mp created,Option.some.inj done⟩
  · rintro ⟨vs,next,o,found,created,done⟩
    exact Assign.bind_some_iff.mpr ⟨_,found,
      Assign.bind_some_iff.mpr ⟨_,created.run,congrArg some done⟩⟩

theorem literal_slot (ok : (Base.literal items).eval h = some (v,final)) :
    ∃ vs next o id, elements h items = some (vs,next) ∧ allocate next o = (v,final) ∧
      v = .object id ∧ next.node id = none ∧ final.node id = some o ∧
      o.prototype = some arrayProto ∧ Arrays.lengthOf o = some (vs.length,true) ∧
      ∀ n, n < Arrays.maxLength →
        o.own (Assign.indexKey n) = (Arrays.slot vs n).map Descriptor.fresh := by
  rw [Base.eval] at ok
  obtain ⟨⟨vs,next⟩,found,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,created,done⟩ := Assign.bind_some_iff.mp tail
  have eq : allocate next o = (v,final) := Option.some.inj done
  obtain ⟨id,object,fresh,now,_⟩ := allocate_fresh next o
  rw [eq] at object now
  obtain ⟨size,proto⟩ := Arrays.literal_length created
  exact ⟨_,_,_,_,found,eq,object,fresh,now,proto,size,Arrays.literal_slot created⟩

theorem read_iff :
    read h i k = some (v,final) ↔
      Get noCalls h i k (.object i) h.nodes.length (.normal v,final) := by
  rw [get_iff,read]
  cases Objects.get noCalls h i k (.object i) h.nodes.length with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    obtain ⟨out,next⟩ := pair
    cases out with
    | normal => exact ⟨fun yes => (by cases yes; rfl),fun yes => (by cases yes; rfl)⟩
    | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

theorem inherited_iff (hit : inherited h i j = some true) (node : h.node j = some o) :
    Prototypes.leads h o.prototype i := by
  unfold inherited at hit
  rw [node] at hit
  exact (Prototypes.walk_iff (h := h) (i := i) (proto := o.prototype)
    (fuel := h.nodes.length) (hit := true) hit).mp rfl

theorem array_prototype (h : Realm) (vs : List V)
    (ok : Arrays.construct (some arrayProto) vs = some o) :
    inherited (allocate h o).2 arrayProto h.nodes.length = some true := by
  have proto := (Arrays.construct_length ok).1
  have node : (allocate h o).2.node h.nodes.length = some o := h.node_allocate o
  unfold inherited
  rw [node]
  change Prototypes.walk _ _ o.prototype (h.nodes ++ [o]).length = _
  rw [proto,List.length_append,List.length_cons,List.length_nil,Prototypes.walk]
  rfl

theorem same_iff (negate : Bool) (x y : V) :
    same negate x y = true ↔ if negate then x ≠ y else x = y := by
  cases negate with
  | false => exact Properties.same_iff x y
  | true =>
    change (!Properties.same x y) = true ↔ x ≠ y
    rw [Bool.not_eq_true',← Bool.not_eq_true,Properties.same_iff]

end JsProof.Test262.ArrayScripts
