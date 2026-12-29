import Test262StackDataReplace
import ObjectArrayDefine

/-!
The direct setter is independent of the receiver's brand or prototype. Use the empty-array literal and non-index DefineOwnProperty projection, the name and arity of the function expression, and the null prototype or Error.prototype as spelled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackData
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

inductive Origin where
  | plain | array | fn | fake | bare
  deriving Repr, Lean.ToExpr

def Origin.view : Origin → Object
  | .plain => StackGuard.plain
  | .array => ErrorIdentity.emptyList .here
  | .fn => GeneratorMeta.fn 1 "fn" 0
  | .fake => {prototype := some home}
  | .bare => {}

theorem ordinaryArray (o : Object) (n : Nat) (w : Bool) (d : Descriptor) :
    Arrays.literal (some 4) [] = some Origin.array.view ∧ key ≠ Assign.lengthKey ∧
    key.arrayIndex = none ∧ Arrays.defineSlot o n w key d = some (o.put key d) ∧
    (o.put key d).own Assign.lengthKey = o.own Assign.lengthKey :=
  ⟨rfl,by decide,rfl,rfl,Object.own_put_other _ (by decide) _⟩

theorem Origin.parent (r : Origin) (ready : Frame h) (fresh : start.nodes.length ≤ i) :
    Parents h i r.view.prototype := by
  cases r with
  | bare => exact .root
  | plain => exact rootOf ready fresh
  | fake => exact toHome ready fresh
  | array =>
    exact ancestor ready fresh (j:=4) (o:={prototype := some 0}) rfl (rootOf ready fresh)
  | fn =>
    exact ancestor ready fresh (j:=1) (o:={prototype := some 0}) rfl (rootOf ready fresh)

structure One where
  value : Text
  expected : Spec
  deriving Repr, Lean.ToExpr

abbrev Request := Origin × One

inductive Tested (h : Store) (r : Origin) (s : Text) : Store → Prop where
  | done : place h false r.view = (i,t) → isError t (.object i) = false →
      Round t i r.view s → Tested h r s t

theorem one (ready : Frame h) (r : Origin) (s : Text) :
    ∃ t, Tested h r s t ∧ Frame t := by
  have after := ready.placed false r.view
  have both : r.view.extensible = true ∧ r.view.own key = none := by
    cases r <;> exact ⟨rfl,rfl⟩
  exact ⟨_,.done rfl (ready.live.fresh false _) (trip (ErrorIdentity.place_node h false r.view)
    (distinct_home ready.size) both.1 both.2 (r.parent after ready.size) s),after⟩

inductive Sequence : Store → List Request → Store → Prop where
  | done : Sequence h [] h
  | step : Tested h r x.value u → Sequence u rest t → Sequence h ((r,x)::rest) t

theorem sequence (ready : Frame h) (xs : List Request) :
    ∃ t, Sequence h xs t ∧ Frame t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons row rest ih =>
    obtain ⟨r,x⟩ := row
    obtain ⟨u,first,a⟩ := one ready r x.value
    obtain ⟨t,more,b⟩ := ih a
    exact ⟨_,.step first more,b⟩

def Matches : List Request → Prop
  | [] => True
  | (_,x)::xs => x.expected = Spec.fresh x.value ∧ Matches xs

def matchesAll : List Request → Bool
  | [] => true
  | (_,x)::xs => decide (x.expected = Spec.fresh x.value) && matchesAll xs

theorem matches_iff (xs : List Request) : matchesAll xs = true ↔ Matches xs := by
  induction xs with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨r,x⟩ := x
    rw [matchesAll,Matches,Bool.and_eq_true,decide_eq_true_eq,ih]

end JsProof.Test262.StackData
