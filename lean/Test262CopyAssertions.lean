import Test262CopyOrder

/-! Coverage of all callbacks and assertions, including destructive
verifyProperty and exact ordered compareArray observations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Objects

theorem string_key_iff (o : Object) (name : List Nat) :
    Key.string name ∈ keys o ↔ ∃ d, o.own (.string name) = some d ∧ d.enumerable = true := by
  rw [keys,List.mem_filter,o.mem_ownKeys]
  constructor
  · rintro ⟨_,visible⟩
    cases found : o.own (.string name) with
    | none => rw [found] at visible; cases visible
    | some d => rw [found] at visible; exact ⟨d,rfl,visible⟩
  · rintro ⟨d,found,visible⟩
    rw [found]
    exact ⟨rfl,visible⟩

theorem symbol_excluded (o : Object) (id : SymbolId) : Key.symbol id ∉ keys o := by
  intro present
  rw [keys,List.mem_filter] at present
  cases present.2

theorem read_iff {h t : Realm} {i : ObjectId} {k : Key} {v : V} :
    read h i k = some (v,t) ↔ Get callbacks h i k (.object i) h.nodes.length (.normal v,t) := by
  rw [get_iff,read]
  constructor
  · intro ok
    cases ran : get callbacks h i k (.object i) h.nodes.length with
    | none => rw [ran] at ok; cases ok
    | some outcome =>
      obtain ⟨result,after⟩ := outcome
      rw [ran] at ok
      cases result with
      | normal => cases ok; rfl
      | _ => cases ok
  · intro ok
    rw [ok]
    rfl

theorem compare_iff (h : Realm) (x : Observation) (v : V) (t : Realm) :
    compare h x v = some t ↔ x.eval h = some (v,t) := by
  rw [compare,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨actual,next⟩,ran,checked⟩
    dsimp only at checked
    split at checked
    · next same =>
      cases (Properties.same_iff _ _).mp same
      cases checked
      exact ran
    · cases checked
  · intro ok
    refine ⟨(v,t),ok,?_⟩
    exact ite_eq_left ((Properties.same_iff _ _).mpr rfl)

def Holds (h : Realm) (test : Test) (t : Realm) : Prop :=
  match test with
  | .same x lit => x.eval h = some (lit.eval,t)
  | .identical x name => ∃ i, h.lookup name = some i ∧ x.eval h = some (.object i,t)
  | .compare items => h.extra.log = some (items.map Literal.eval) ∧ h = t
  | .verify name p =>
    ∃ i n obj, h.lookup "obj" = some i ∧ expectation p = some n ∧
      h.node i = some obj ∧ obj.own (.string name) = some (.fresh (num n)) ∧
      t = probe h i obj (.string name) (num n) (trial n)

theorem test_iff (h : Realm) (test : Test) (t : Realm) :
    test.eval h = some t ↔ Holds h test t := by
  cases test with
  | same => exact compare_iff _ _ _ _
  | identical =>
    rw [Test.eval,Assign.bind_some_iff]
    constructor
    · rintro ⟨i,bound,got⟩
      exact ⟨i,bound,(compare_iff _ _ _ _).mp got⟩
    · rintro ⟨i,bound,got⟩
      exact ⟨i,bound,(compare_iff _ _ _ _).mpr got⟩
  | compare =>
    rw [Test.eval,Holds]
    constructor
    · intro ok
      split at ok
      · next eq => exact ⟨eq,Option.some.inj ok⟩
      · cases ok
    · rintro ⟨eq,rfl⟩
      exact ite_eq_left eq
  | verify =>
    rw [Test.eval,Assign.bind_some_iff]
    constructor
    · rintro ⟨i,found,checked⟩
      obtain ⟨n,accept,ran⟩ := Assign.bind_some_iff.mp checked
      obtain ⟨obj,node,own,result⟩ := verified_iff.mp ran
      exact ⟨i,n,obj,found,accept,node,own,result⟩
    · rintro ⟨i,n,obj,found,accept,node,own,result⟩
      exact ⟨i,found,Assign.bind_some_iff.mpr ⟨n,accept,verified_iff.mpr ⟨obj,node,own,result⟩⟩⟩

theorem Holds.probed {h t : Realm} {name : List Nat} {p : Property}
    (pass : Holds h (.verify name p) t) :
    ∃ i n, h.lookup "obj" = some i ∧ expectation p = some n ∧
      Probed callbacks h i (.string name) (num n) (trial n) t := by
  obtain ⟨i,n,obj,found,accept,node,own,result⟩ := pass
  exact ⟨i,n,found,accept,verify_sound callbacks (verified_iff.mpr ⟨obj,node,own,result⟩)⟩

inductive Checked : Realm → List Test → Realm → Prop where
  | nil : Checked h [] h
  | next : Holds h test t → Checked t tail after → Checked h (test :: tail) after

theorem tests_iff (h : Realm) (tests : List Test) (after : Realm) :
    runTests h tests = some after ↔ Checked h tests after := by
  induction tests generalizing h with
  | nil => exact ⟨fun eq => (by cases eq; exact .nil),fun ok => by cases ok; rfl⟩
  | cons test tail ih =>
    rw [runTests,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .next ((test_iff _ _ _).mp first) ((ih _).mp rest)
    · intro ok
      cases ok with
      | next first rest => exact ⟨_,(test_iff _ _ _).mpr first,(ih _).mpr rest⟩

end JsProof.Test262.CopyScripts
