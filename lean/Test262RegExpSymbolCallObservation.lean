import Test262RegExpSymbolCallMethod

/-! Array.isArray must refer to a match-result allocation. A lookup
returning an object with a length property is insufficient. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.RegExpSymbolCall
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpExecArguments (read Saw saw)
open RegExpLiveCursor (place Placed placed safe)
open RegExpIterator (globalId functionPrototype)
open RegExpItems (objId)
open StringFlags (prototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpArrayResult (Origin Classified tracked)

theorem stillArray {h t : World} (origin : Origin 1 j h) (existsNow : t.node j = some o) :
    Classified 1 j t := by
  have made : ∃ (u : World) (a : Objects.Object) (created : World),
      RegExpArrayResult.Shape 1 a ∧ u.allocate a = (j,created) := by
    cases origin with
    | single hit =>
      cases hit with
      | found eq _ _ _ => exact ⟨_,_,_,.captures,eq⟩
    | many eq _ _ => exact ⟨_,_,_,.empty,eq⟩
  obtain ⟨u,a,_,shape,allocation⟩ := made
  have whereAt : j = u.nodes.length := (congrArg Prod.fst allocation).symm
  subst j
  refine ⟨u,a,_,shape,u.allocate_fresh a,rfl,u.node_allocate a,?_⟩
  have ordinary : (tracked u).Ordered t := by
    intro _ _ _ _ _ _ impossible
    cases impossible
  apply (Arrays.isArray_iff ordinary).mpr
  exact ⟨.array existsNow (Nat.beq_refl _),rfl⟩

inductive Test where
  | same (x : Datum)
  | array (wanted : Bool)
  | size (n : Nat)
  | entry (i : Nat) (s : Text)
  deriving Lean.ToExpr

def observe (h : World) : Objects.Value → Test → Bool
  | .primitive d,.same x => Harness.same d x
  | .object arr,.array wanted =>
    (resolve h RegExpItems.brandPath && (h.node arr).isSome) && wanted
  | .object arr,.size n => read h arr Assign.lengthKey (.number (.ofNat n))
  | .object arr,.entry i s => read h arr (Assign.indexKey i) (.text s)
  | _,_ => false

inductive Observed (h : World) : Objects.Value → Test → Prop where
  | same : Harness.same d x = true → Observed h (.primitive d) (.same x)
  | array : Resolved h RegExpItems.brandPath → Classified 1 arr h →
      Observed h (.object arr) (.array true)
  | size : Saw h arr Assign.lengthKey (.number (.ofNat n)) → Observed h (.object arr) (.size n)
  | entry : Saw h arr (Assign.indexKey i) (.text s) → Observed h (.object arr) (.entry i s)

theorem observed (call : Invoked c f h x v t) (ok : observe u v test = true) :
    Observed u v test := by
  cases v with
  | symbol => cases test <;> cases ok
  | primitive => cases test <;> first | exact .same ok | cases ok
  | object arr =>
    cases test with
    | same => cases ok
    | size => exact .size (saw ok)
    | entry => exact .entry (saw ok)
    | array =>
      obtain ⟨left,wanted⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨path,node⟩ := Bool.and_eq_true_iff.mp left
      cases wanted
      cases live : u.node arr with
      | none => rw [live] at node;cases node
      | some => exact .array (resolved path) (stillArray (arrayOrigin call) live)

def expectations (name : String) (u : World) (v : Objects.Value) : List Test → Bool
  | [] => true
  | x::xs => ((binding name v).check u && observe u v x) && expectations name u v xs

inductive Observations (name : String) (u : World) (v : Objects.Value) : List Test → Prop where
  | done : Observations name u v []
  | more : (binding name v).Read u → Observed u v x → Observations name u v xs →
      Observations name u v (x::xs)

theorem observed_all (call : Invoked c f h x v t) (ok : expectations name u v xs = true) :
    Observations name u v xs := by
  induction xs with
  | nil => exact .done
  | cons head tail ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨found,test⟩ := Bool.and_eq_true_iff.mp first
    exact .more (Lookup.read found) (observed call test) (ih rest)

end JsProof.Test262.RegExpSymbolCall
