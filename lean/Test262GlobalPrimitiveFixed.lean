import Test262GlobalVisibilityStart
import ObjectDelete
import Test262Number

/-!
ECMA-262 §§19.1.1–3. The ordinary global's own data descriptors are installed from the shared realm table. The Set, Get and Delete facts hold on every ordinary heap with the same entry, for arbitrary handlers and RHS values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
abbrev V := Objects.Value

inductive Name where
  | infinity
  | nan
  | undef
  deriving DecidableEq, Lean.ToExpr

def Name.word : Name → String
  | .infinity => "Infinity"
  | .nan => "NaN"
  | .undef => "undefined"

def Name.value : Name → Datum
  | .infinity => .number .posInfinity
  | .nan => .number .nan
  | .undef => .undef

def Name.site : Name → Constants.Site
  | .infinity => ⟨.global,.infinity,false⟩
  | .nan => ⟨.global,.nan,false⟩
  | .undef => ⟨.global,.undefined,false⟩

def Name.key (x : Name) := varKey x.word

def Name.fixed (x : Name) : Descriptor := .data (.primitive x.value) false false false

theorem standard (x : Name) (ids : Constants.Addresses) :
    Constants.siteAt ["this"] x.word = some x.site ∧ x.site.descriptor ids = x.fixed := by
  cases x <;> exact ⟨rfl,rfl⟩

def kind : Datum → Text
  | .undef => ascii "undefined"
  | .null => ascii "object"
  | .flag _ => ascii "boolean"
  | .number _ => ascii "number"
  | .big _ => ascii "bigint"
  | .text _ => ascii "string"

variable {S : Type} {h t : Heap S} {i : ObjectId} {x : Name} {o : Object}

structure Fixed (x : Name) (h : Heap S) (i : ObjectId) : Prop where
  slot : ∃ o, h.node i = some o ∧ o.own x.key = some x.fixed

theorem Fixed.load (entry : Fixed x h i) (call : Calls S) :
    Get call h i x.key (.object i) 1 (.normal (.primitive x.value),h) := by
  obtain ⟨o,node,slot⟩ := entry.slot
  exact ⟨_,.own node slot,.data⟩

theorem Fixed.remove (entry : Fixed x h i) :
    Deletion.remove h i x.key = some (.normal false,h) := by
  obtain ⟨o,node,slot⟩ := entry.slot
  exact Deletion.remove_iff.mpr (.locked node slot rfl)

theorem Fixed.hidden (entry : Fixed x h i) : ¬ ForIn.Visible h (some i) (ascii x.word) := by
  obtain ⟨o,node,slot⟩ := entry.slot
  intro seen
  cases (ForIn.own_visible node slot).mp seen

theorem Fixed.reject (entry : Fixed x h i) (call : Calls S) (v : V) :
    Set call h i x.key v (.object i) 1 (.normal false,h) := by
  obtain ⟨o,node,slot⟩ := entry.slot
  exact ⟨_,.own node slot,.readonly⟩

def finish (strict : Bool) (rhs : V) (status : Outcome S Bool) :=
  if strict then strictResult rhs status else status.map (fun _ => rhs)

def Assign (x : Name) (h : Heap S) (i : ObjectId) (strict : Bool)
    (v : V) (call : Calls S) (out : Outcome S V) :=
  ∃ status, Set call h i x.key v (.object i) 1 status ∧ finish strict v status = out

theorem Fixed.assign_iff (entry : Fixed x h i) :
    Assign x h i strict v call out ↔ out = (if strict then .typeError else .normal v,h) := by
  constructor
  · rintro ⟨result,step,rfl⟩
    have eq := step.deterministic (entry.reject call v)
    cases eq
    cases strict <;> rfl
  · rintro rfl
    exact ⟨_,entry.reject call v,by cases strict <;> rfl⟩

theorem Fixed.retained (entry : Fixed x h i) (write : Assign x h i strict rhs call (c,t)) :
    t = h ∧ ∀ handlers, Get handlers t i x.key (.object i) 1 (.normal (.primitive x.value),t) := by
  cases entry.assign_iff.mp write
  exact ⟨rfl,entry.load⟩

def locked (x : Name) : Object := ({} : Object).put x.key x.fixed
def root (x : Name) : Store := GlobalVisibility.ObjectAt (locked x)

theorem root_fixed (x : Name) : Fixed x (root x) 0 :=
  ⟨locked x,rfl,Object.own_put _ _ _⟩

theorem Fixed.fresh (entry : Fixed x h i) (obj : Object) : Fixed x (h.allocate obj).2 i := by
  obtain ⟨o,node,slot⟩ := entry.slot
  exact ⟨o,Heap.allocate_preserves node obj,slot⟩

end JsProof.Test262.GlobalPrimitive
