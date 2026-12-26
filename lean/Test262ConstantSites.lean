import Test262ConstantNumbers
import Test262ConstantSyntax

/-! Named references and ordinary own data entries in a fresh standard
realm. Typed-array instances expose only [[Prototype]] here. The model
assumes the intrinsic constructors and Object.getPrototypeOf are intact.
No element access, species dispatch or arbitrary creation is admitted. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constants
open Objects Values

inductive Identity where
  | global
  | intrinsic (name : String)
  | prototype (name : String)
  deriving DecidableEq

abbrev Addresses := Identity → ObjectId

private def boundName : String → Option Identity
  | "globalThis" => some .global
  | "Math" => some (.intrinsic "Math")
  | "JSON" => some (.intrinsic "JSON")
  | "Atomics" => some (.intrinsic "Atomics")
  | "Reflect" => some (.intrinsic "Reflect")
  | key => (Properties.intrinsicArity key).map (fun _ => .intrinsic key)

-- The constructor names in §19.3 are precisely the upper-case entries
-- in intrinsicArity. Proxy lacks its own prototype data property.
def hasPrototype (name : String) : Bool :=
  match bytes name with
  | [] => false
  | c :: _ => 'A' ≤ c && c ≤ 'Z' && name != "Proxy" &&
      (Properties.intrinsicArity name).isSome

inductive Slot where
  | reference (id : Identity)
  | undefined
  | infinity
  | nan
  | finite (p : Positive)

def Slot.identity : Slot → Option Identity
  | .reference key => some key
  | _ => none

def Slot.value (ids : Addresses) : Slot → Objects.Value
  | .reference key => .object (ids key)
  | .undefined => .primitive .undef
  | .infinity => .primitive (.number .posInfinity)
  | .nan => .primitive (.number .nan)
  | .finite p => .primitive (.number p.value)

-- NaN satisfies neither oldValue <= 0 nor oldValue < Infinity.
-- The helper therefore takes the same zero branch as positive infinity.
def Slot.trial : Slot → Objects.Value
  | .reference _ | .undefined => .primitive (.text ((bytes "unlikelyValue").map Char.toNat))
  | .infinity | .nan => .primitive (.number .posZero)
  | .finite p => .primitive (.number p.trial)

theorem Slot.different (slot : Slot) (ids : Addresses) : slot.value ids ≠ slot.trial := by
  cases slot with
  | finite p =>
    intro eq
    exact p.different (Datum.number.inj (Objects.Value.primitive.inj eq))
  | infinity =>
    change Objects.Value.primitive (.number .posInfinity) ≠ .primitive (.number .posZero)
    decide +kernel
  | _ => intro eq; cases eq

theorem Slot.reference_value {slot : Slot} {name : Identity}
    (present : slot.identity = some name) (ids : Addresses) :
    slot.value ids = .object (ids name) := by
  cases slot <;> cases present
  rfl

structure Site where
  holder : Identity
  slot : Slot
  mutable : Bool

def Site.descriptor (site : Site) (ids : Addresses) : Descriptor :=
  .data (site.slot.value ids) site.mutable false site.mutable

private def global : String → Option Site
  | "undefined" => some ⟨.global,.undefined,false⟩
  | "Infinity" => some ⟨.global,.infinity,false⟩
  | "NaN" => some ⟨.global,.nan,false⟩
  | key => (boundName key).map (fun name => ⟨.global,.reference name,true⟩)

-- The path alone determines the initial descriptor. The expected
-- attributes and value of the parsed assertion play no part here.
def siteAt : List String → String → Option Site
  | ["this"], key | ["globalThis"], key => global key
  | ["Math"], key => (math key).map (fun p => ⟨.intrinsic "Math",.finite p,false⟩)
  | [name], "prototype" =>
    if hasPrototype name then some ⟨.intrinsic name,.reference (.prototype name),false⟩
    else none
  | [name], "BYTES_PER_ELEMENT" =>
    (width name).map (fun p => ⟨.intrinsic name,.finite p,false⟩)
  | [name,"prototype"], "BYTES_PER_ELEMENT" =>
    (width name).map (fun p => ⟨.prototype name,.finite p,false⟩)
  | _, _ => none

def lookup (s : Statement) := siteAt s.base.target s.base.property

theorem lookup_path {s t : Statement} (target : s.base.target = t.base.target)
    (key : s.base.property = t.base.property) : lookup s = lookup t := by
  rw [lookup,lookup,target,key]

def Reference.resolve : Reference → Option Identity
  | .binding name => boundName name
  | .prototype name => if hasPrototype name then some (.prototype name) else none
  | .ofNew name => (width name).map (fun _ => .prototype name)

-- A no-argument direct construction of a concrete typed array creates a
-- fresh zero-length instance with the matching prototype. The temporary
-- instance is unobservable after the intrinsic getPrototypeOf operation.
def emptyInstance (ids : Addresses) (name : String) : Option Object :=
  (width name).map (fun _ => { prototype := some (ids (.prototype name)) })

def Reference.evaluate (ids : Addresses) : Reference → Option Objects.Value
  | .binding name => (boundName name).map (fun key => .object (ids key))
  | .prototype name =>
      if hasPrototype name then some (.object (ids (.prototype name))) else none
  | .ofNew name => do
    let temp ← emptyInstance ids name
    return .object (← temp.prototype)

theorem Reference.constructed {name : String} {p : Positive}
    (typed : width name = some p) (ids : Addresses) :
    ∃ o, emptyInstance ids name = some o ∧ o.prototype = some (ids (.prototype name)) ∧
      (Reference.ofNew name).evaluate ids = some (.object (ids (.prototype name))) := by
  rw [Reference.evaluate,emptyInstance,typed]
  exact ⟨_,rfl,rfl,rfl⟩

theorem Reference.evaluated {expr : Reference} {name : Identity}
    (resolved : expr.resolve = some name) (ids : Addresses) :
    expr.evaluate ids = some (.object (ids name)) := by
  cases expr with
  | binding key =>
    rw [Reference.resolve] at resolved
    rw [Reference.evaluate,resolved]
    rfl
  | prototype key =>
    rw [Reference.resolve] at resolved
    split at resolved
    next ok =>
      cases resolved
      rw [Reference.evaluate,ite_eq_left ok]
    next => cases resolved
  | ofNew key =>
    rw [Reference.resolve] at resolved
    cases typed : width key with
    | none => rw [typed] at resolved; cases resolved
    | some p =>
      rw [typed] at resolved
      cases resolved
      obtain ⟨_,_,_,read⟩ := constructed typed ids
      exact read

end JsProof.Test262.Constants
