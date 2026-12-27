import Test262InheritedExec

/-! The empty constructor observes the replacement prototype via its
ordinary Get operation. No proxy or species override is available here.
Fresh instance identity and its direct prototype are independent of
the initial array length and elements. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.InheritedScripts
open Objects CallbackScripts

variable {h t : Realm} {p : ObjectId}

theorem brand_iff {v : V} {b : Bool} :
    brand h v = some (.normal b) ↔ Arrays.Classifies brands h v (.normal b) := by
  constructor
  · exact Arrays.classify_sound
  · intro classified
    have ordered : brands.Ordered h := by intro _ _ _ _ _ _ impossible; cases impossible
    have ok := (Arrays.isArray_iff ordered).mpr ⟨classified,rfl⟩
    obtain ⟨result,hit,eq⟩ := Assign.map_some ok
    cases eq
    exact hit

def Created (h : Realm) (p : ObjectId) (t : Realm) : Prop :=
  ∃ replaced ready i fresh,
    Objects.Set noCalls h ctor protoKey (.object p) (.object ctor) h.nodes.length
      (.normal true,replaced) ∧
    Get noCalls replaced ctor protoKey (.object ctor) replaced.nodes.length
      (.normal (.object p),ready) ∧
    Arrays.Classifies brands ready (.object p) (.normal true) ∧
    ready.allocate {prototype := some p} = (i,fresh) ∧
    Arrays.Classifies brands fresh (.object i) (.normal false) ∧
    t = SearchEffects.bindName fresh "f" (.object i)

private theorem guarded {P : Prop} [Decidable P] {x : Unit}
    (ok : (guard P : Option Unit) = some x) : P := by
  by_cases yes : P
  · exact yes
  · unfold guard at ok
    rw [ite_eq_right yes] at ok
    cases ok

theorem construct_iff : construct h p = some t ↔ Created h p t := by
  constructor
  · intro ok
    obtain ⟨⟨res,replaced⟩,wrote,after⟩ := Assign.bind_some_iff.mp ok
    cases res with
    | normal b =>
      cases b with
      | false => cases after
      | true =>
        obtain ⟨⟨v,ready⟩,read,tail⟩ := Assign.bind_some_iff.mp after
        cases v with
        | normal x =>
          cases x with
          | object actual =>
            obtain ⟨_,equal,more⟩ := Assign.bind_some_iff.mp tail
            cases guarded equal
            obtain ⟨_,array,final⟩ := Assign.bind_some_iff.mp more
            obtain ⟨_,ord,eq⟩ := Assign.bind_some_iff.mp final
            cases eq
            exact ⟨replaced,ready,_,_,set_iff.mpr wrote,get_iff.mpr read,
              brand_iff.mp (guarded array),rfl,brand_iff.mp (guarded ord),rfl⟩
          | _ => cases tail
        | _ => cases tail
    | _ => cases after
  · rintro ⟨replaced,ready,i,fresh,wrote,read,array,allocated,ord,rfl⟩
    have set : replace h p = some (.normal true,replaced) := set_iff.mp wrote
    have get : lookupProto replaced = some (.normal (.object p),ready) := get_iff.mp read
    refine Assign.bind_some_iff.mpr ⟨_,set,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,get,?_⟩
    dsimp only
    rw [brand_iff.mpr array,allocated]
    dsimp only
    rw [brand_iff.mpr ord]
    rw [show (guard (p = p) : Option Unit) = some () from ite_eq_left rfl]
    rfl

theorem fresh_receiver (made : Created h p t) :
    ∃ i, SearchEffects.lookup t "f" = some (.object i) ∧
      t.node i = some {prototype := some p} ∧
      Arrays.Classifies brands t (.object i) (.normal false) ∧
      Arrays.Classifies brands t (.object p) (.normal true) ∧ i ≠ p := by
  obtain ⟨_,ready,i,fresh,_,_,array,allocated,ord,rfl⟩ := made
  cases allocated
  refine ⟨ready.nodes.length,rfl,ready.node_allocate _,?_,?_,?_⟩
  · cases ord with
    | ordinary node off _ => exact .ordinary node off rfl
    | proxy _ _ impossible => cases impossible
  · cases array with
    | array node isArray => exact .array (Heap.allocate_preserves node _) isArray
    | proxy _ _ impossible => cases impossible
  · intro same
    cases array with
    | array node _ => exact (Nat.ne_of_lt (Heap.node_lt node)) same.symm
    | proxy _ _ impossible => cases impossible

def Prepared (p : Program) (table : Table) (t : Realm) : Prop :=
  ∃ h proto before, instantiate [] declared (p.items.filterMap plain) = some (table,h) ∧
    p.prototype.eval h = some (.object proto,before) ∧ Created before proto t

theorem bootstrap_iff {program : Program} {table : Table} :
    bootstrap program = some (table,t) ↔ Prepared program table t := by
  constructor
  · intro ok
    obtain ⟨⟨functions,h⟩,declarations,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨v,before⟩,prototype,rest⟩ := Assign.bind_some_iff.mp tail
    cases v with
    | object i =>
      obtain ⟨_,built,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨_,_,_,declarations,prototype,construct_iff.mp built⟩
    | _ => cases rest
  · rintro ⟨h,proto,before,declarations,prototype,built⟩
    exact Assign.bind_some_iff.mpr ⟨_,declarations,Assign.bind_some_iff.mpr ⟨_,prototype,
      Assign.bind_some_iff.mpr ⟨_,construct_iff.mpr built,rfl⟩⟩⟩

end JsProof.Test262.InheritedScripts
