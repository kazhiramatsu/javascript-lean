import Test262ClassForbiddenFacts
import ObjectRules

/-!
ECMA-262 (2025) §§10.2.4, 17.1. The own restriction applies even to
non-strict async code. The optional own property of the non-strict
ordinary helper is a separate, explicitly parameterized observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Objects (Object Heap Descriptor Key)
open Classes.Restricted (RestrictedKey Own Probe Execution)
open Values

def text (x : String) := (bytes x).map Char.toNat

def property (x : String) : Key := .string (text x)

def poison : Descriptor := .accessor (some 2) (some 2) false true

def functionPrototype : Object :=
  { prototype := some 0
    properties := [(property "caller",poison),(property "arguments",poison)] }

/-- The projected async function or async generator has zero parameters.
    Its function kind is independent of the strictness of the caller. -/
def active (generator : Bool) (display : String) : Object :=
  { prototype := some 3
    properties := [(property "length",.data (.primitive (.number (.ofNat 0))) false false true),
      (property "name",.data (.primitive (.text (text display))) false false true)] ++
      if generator then [(property "prototype",.data (.object 5) true false false)] else [] }

abbrev Log := List (Objects.ObjectId × Objects.Value × List Objects.Value)

/-- 0 Object.prototype, 1 Function.prototype, 2 %ThrowTypeError%, 3
    the function kind's intrinsic prototype, 4 the active function, 5
    its generator instance prototype when present. The projection keeps
    just the properties and links needed for the two name queries. -/
def realm (generator : Bool) (display : String) : Heap Log :=
  ⟨[({} : Object),functionPrototype,{prototype := some 1,extensible := false},
    {prototype := some 1},active generator display] ++ (if generator then [({} : Object)] else []),[]⟩

def invoke : Objects.Calls Log := fun getter receiver args h =>
  (.typeError,{h with extra := h.extra ++ [(getter,receiver,args)]})

def own (generator : Bool) (display : String) (k : RestrictedKey) :=
  ((active generator display).own (property k.text)).isSome

theorem missing (generator : Bool) (display : String) (k : RestrictedKey) :
    (active generator display).own (property k.text) = none := by
  cases generator <;> cases k <;> rfl

theorem absent (generator : Bool) (display : String) (k : RestrictedKey) :
    own generator display k = false := by rw [own,missing];rfl

/-- An ordinary property read, unlike hasOwnProperty, would invoke the
    inherited thrower once, with the original function as receiver. -/
theorem inherited (generator : Bool) (display : String) (k : RestrictedKey) :
    let h := realm generator display
    h.node 4 = some (active generator display) ∧
    h.extra = [] ∧ own generator display k = false ∧
    Objects.Get invoke h 4 (property k.text) (.object 4) 3
      (.typeError,{h with extra := [(2,.object 4,[])]}) := by
  intro h
  refine ⟨rfl,rfl,absent ..,Objects.get_iff.mpr ?_⟩
  cases generator <;> cases k <;> rfl

inductive Observation where
  | direct (key : RestrictedKey) (present expected : Bool)
  | indirect (execution : Execution) (expected : Nat)
  deriving Repr

def observe (generator : Bool) (display : String) (host : Own) : Probe → Observation
  | .direct key expected => .direct key (own generator display key) expected
  | .indirect b => .indirect (b.execute host) b.expected

def Observation.good : Observation → Prop
  | .direct _ found expected => found = expected
  | .indirect r expected => r.Passed expected

def Observation.ok : Observation → Bool
  | .direct _ found expected => decide (found = expected)
  | .indirect r expected =>
    (!r.compare || decide (r.value = .number expected)) &&
    (!r.distinguish || decide (r.value ≠ .active))

theorem Observation.ok_iff (o : Observation) : o.ok = true ↔ o.good := by
  cases o with
  | direct k got expected => rw [ok,good,decide_eq_true_eq]
  | indirect r expected =>
    rw [ok,good,Execution.Passed,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b⟩
      constructor
      · intro compare
        rw [compare] at a
        exact of_decide_eq_true a
      · intro distinguish
        rw [distinguish] at b
        exact of_decide_eq_true b
    · rintro ⟨a,b⟩
      constructor
      · cases compare : r.compare with
        | true => exact decide_eq_true (a compare)
        | false => rfl
      · cases distinguish : r.distinguish with
        | true => exact decide_eq_true (b distinguish)
        | false => rfl

end JsProof.Test262.AsyncForbidden
