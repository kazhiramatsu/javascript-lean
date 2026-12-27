import ObjectIntegrityCheck
import ObjectArrayCreate
import Test262DynamicOptionErrors
import Test262DynamicActiveRun

/-!
ECMA-262 (2025) 13.2.8.4, 13.3.6.2 and 13.3.8. Each template site executes once. Arrays are represented locally, with separate identity space for template arrays and raw arrays. Promises are ordinary non-callable objects. An abrupt argument evaluation propagates its own reason ahead of any attempted call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicInvoke
open Values
open Objects.Integrity (protect Holds protect_holds)

inductive Arguments where
  | numbers (args : List Number)
  | spreadEmpty
  | template (head : Text) (hole : Option (Number × Text))
  deriving Repr

structure Probe where
  path : Text
  args : Arguments
  deriving Repr

-- The scanner excludes escapes. Cooked and raw text therefore agree.
def templateArray (parts : List Text) :=
  Objects.Arrays.build none parts.length
    (parts.map (fun t => some (.primitive (.text t))))

def rawKey := Objects.Key.string (DynamicActive.Intrinsic.ascii "raw")

structure Template where
  site : Nat
  cooked : Objects.Object
  raw : Objects.Object
  deriving Repr

def create (i : Nat) (parts : List Text) : Template :=
  let data := templateArray parts
  let raw := protect .frozen data
  let cooked := data.put rawKey (.data (.object (2*i+1)) false false false)
  ⟨i,protect .frozen cooked,raw⟩

theorem frozen (i : Nat) (parts : List Text) :
    Holds .frozen (create i parts).cooked ∧ Holds .frozen (create i parts).raw :=
  ⟨protect_holds _ _,protect_holds _ _⟩

theorem raw_link (i : Nat) (parts : List Text) :
    (create i parts).cooked.own rawKey =
      some (.data (.object (2*i+1)) false false false) := by
  change (protect .frozen ((templateArray parts).put rawKey _)).own rawKey = _
  rw [Objects.Integrity.own,Objects.Object.own_put]
  rfl

inductive Parameter where
  | number (n : Number)
  | template (obj : Template)
  deriving Repr

def arguments (i : Nat) : Arguments → List Parameter
  | .numbers xs => xs.map .number
  | .spreadEmpty => []
  | .template h none => [.template (create i [h])]
  | .template h (some (n,t)) => [.template (create i [h,t]),.number n]

-- A pristine Array iterator with nextIndex 0 completes on its first
-- step before any indexed read or user intervention.
theorem spread_empty (i : Nat) :
    ∃ o, Objects.Arrays.literal none [] = some o ∧
      Objects.Arrays.lengthOf o = some (0,true) ∧ arguments i .spreadEmpty = [] :=
  ⟨_,rfl,rfl,rfl⟩

theorem interpolation (i : Nat) (h t : Text) (n : Number) :
    arguments i (.template h (some (n,t))) =
      [.template (create i [h,t]),.number n] := rfl

inductive Target where
  | promise (id : Nat)
  | callback
  deriving Repr

def callable : Target → Bool
  | .promise _ => false
  | .callback => true

inductive Completion where
  | normal
  | typeError
  | thrown (id : Nat)
  deriving Repr

-- An abrupt argument list precedes the callability check. The only
-- callable in this projection is an empty ordinary function.
def invoke (target : Target) : Except Nat (List Parameter) → Completion
  | .error id => .thrown id
  | .ok _ => if callable target then .normal else .typeError

theorem abrupt (target : Target) (err : Nat) :
    invoke target (.error err) = .thrown err := rfl

theorem type_error (i : Nat) (a : Arguments) :
    invoke (.promise i) (.ok (arguments i a)) = .typeError ∧
    DynamicOption.sameCtor .type .type = true :=
  ⟨rfl,rfl⟩

end JsProof.Test262.DynamicInvoke
