import Test262PrototypeBoundaryCall

/-! A throw assertion observes the constructor of the thrown value.
Its final heap is reused by the optional getPrototypeOf assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeBoundary
open Objects
open DescriptorScripts (Store State V root)
open Objects.Iteration

def expected (proxy : ObjectId) : Reference → V
  | .objectProto => .object root
  | .null => .primitive .null
  | .proxy => .object proxy
  | .owner => .object owner
  | .leaf => .object leaf

def equals (value : V) : Option Reply → Bool
  | some (.normal v,h) => !h.extra.invalid && decide (v = value)
  | _ => false

theorem equals_value (yes : equals value result = true) :
    ∃ h, result = some (.normal value,h) ∧ h.extra.invalid = false := by
  cases result with
  | none => cases yes
  | some out =>
    obtain ⟨exit,h⟩ := out
    cases exit with
    | normal v =>
      obtain ⟨safe,eq⟩ := Bool.and_eq_true_iff.mp yes
      cases of_decide_eq_true eq
      exact ⟨h,rfl,(Bool.not_eq_true' _).mp safe⟩
    | typeError | throwValue => cases yes

def post (r : Identity) (h : Store) : Option Reference → Bool
  | none => true
  | some ref => equals (expected r.proxy ref) (getLink r h)

def caught (custom : Bool) (h : Store) : Objects.Completion V → Bool
  | .typeError => !custom
  | .throwValue (.object i) => custom &&
      decide (Indexed.read h i ctorKey = some (.object constructor))
  | _ => false

def Recognized (custom : Bool) (h : Store) (result : Objects.Completion V) : Prop :=
  if custom then ∃ i, result = .throwValue (.object i) ∧
    Get PrototypeChange.invoke h i ctorKey (.object i) h.nodes.length
      (.normal (.object constructor),h)
  else result = .typeError

theorem recognized (ok : caught custom h result = true) : Recognized custom h result := by
  cases result with
  | typeError => cases custom with
    | true => cases ok
    | false => rfl
  | normal => cases ok
  | throwValue v =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨yes,found⟩ := Bool.and_eq_true_iff.mp ok
      rw [Recognized,ite_eq_left yes]
      exact ⟨i,rfl,Indexed.get_data (of_decide_eq_true found) _⟩

def usesAccessor : Operation → Bool
  | .assign | .getter => true
  | _ => false

def test (optional : Bool) (c : Caught) : Bool := Id.run do
  if optional != usesAccessor c.operation then return false
  let some (r,h) := setup optional c | return false
  let (v,t) := operand h c.freshValue
  let some (result,u) := perform r t v c.operation | return false
  return !u.extra.invalid && caught c.custom u result && post r u c.after

def Thrown (optional : Bool) (c : Caught) : Prop :=
  optional = usesAccessor c.operation ∧
  ∃ r h v t result u, setup optional c = some (r,h) ∧ operand h c.freshValue = (v,t) ∧
    perform r t v c.operation = some (result,u) ∧ u.extra.invalid = false ∧
    Recognized c.custom u result ∧ post r u c.after = true

theorem threw {optional : Bool} (ok : test optional c = true) : Thrown optional c := by
  unfold test at ok
  by_cases optionalEq : optional = usesAccessor c.operation
  · subst optional
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
    cases realm : setup (usesAccessor c.operation) c with
    | none => rw [realm] at ok;cases ok
    | some pair =>
      obtain ⟨r,h⟩ := pair
      simp only [realm] at ok
      let p := operand h c.freshValue
      cases ran : perform r p.2 p.1 c.operation with
      | none => rw [ran] at ok;cases ok
      | some z =>
        obtain ⟨result,u⟩ := z
        rw [ran] at ok
        obtain ⟨more,posterior⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨valid,matched⟩ := Bool.and_eq_true_iff.mp more
        exact ⟨rfl,r,h,p.1,p.2,result,u,realm,rfl,ran,(Bool.not_eq_true' _).mp valid,
          recognized matched,posterior⟩
  · have diff : (optional != usesAccessor c.operation) = true := bne_iff_ne.mpr optionalEq
    rw [ite_eq_left diff] at ok;cases ok

def shadow (optional : Bool) (ref : Reference) :=
  match shadowed optional with
  | some (.normal (.object i),h) => !h.extra.invalid && decide (i = leaf) &&
      equals (expected subject ref) (Lineage.direct h owner)
  | _ => false

def accepted (optional : Bool) : Code → Bool
  | .caught c => test optional c
  | .shadow ref => shadow optional ref

def Verified (optional : Bool) : Code → Prop
  | .caught c => Thrown optional c
  | .shadow ref => ∃ h u, shadowed optional = some (.normal (.object leaf),h) ∧
      h.extra.invalid = false ∧ Lineage.direct h owner = some (.normal (expected subject ref),u)

theorem accepted_sound {optional : Bool} (ok : accepted optional c = true) :
    Verified optional c := by
  cases c with
  | caught c => exact threw ok
  | shadow ref =>
    change shadow optional ref = true at ok
    unfold shadow at ok
    cases ran : shadowed optional with
    | none => rw [ran] at ok;cases ok
    | some pair =>
      obtain ⟨exit,h⟩ := pair
      rw [ran] at ok
      cases exit with
      | typeError | throwValue => cases ok
      | normal v =>
        cases v with
        | primitive | symbol => cases ok
        | object i =>
          obtain ⟨more,yes⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨safe,same⟩ := Bool.and_eq_true_iff.mp more
          obtain ⟨u,did,_⟩ := equals_value yes
          rw [of_decide_eq_true same] at ran
          exact ⟨h,u,ran,(Bool.not_eq_true' _).mp safe,did⟩

end JsProof.Test262.PrototypeBoundary
