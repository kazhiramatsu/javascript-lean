import Test262DescriptorCopies
import ObjectPlainReceiver

/-! The descriptor bag is allocated after the first snapshot on the
assignment path. On the accessor path the same bag and the very same
getter are used twice. All numeric literals are small naturals. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRepeat
open Objects
open Objects.Properties (Field Hooks defineProperty)
open DescriptorScripts (boolean normalObject)
open DescriptorCopies (Mode Copy)

inductive Setup where
  | assigned (first again : Nat) (enumerable writable configurable : Bool)
  | getter (enumerable configurable : Bool)
  deriving Repr, Lean.ToExpr

def num (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def Setup.literal : Setup → Object
  | .assigned _ n e w c =>
    let a := normalObject.put Field.value.key (.fresh (num n))
    let a := a.put Field.enumerable.key (.fresh (boolean e))
    (a.put Field.writable.key (.fresh (boolean w))).put Field.configurable.key (.fresh (boolean c))
  | .getter e c =>
    let a := normalObject.put Field.getter.key (.fresh (.object 2))
    (a.put Field.enumerable.key (.fresh (boolean e))).put Field.configurable.key (.fresh (boolean c))

def Setup.fields : Setup → List Field
  | .assigned .. => [.value,.enumerable,.writable,.configurable]
  | .getter .. => [.getter,.enumerable,.configurable]

def Setup.mode : Setup → Mode
  | .assigned .. => .strict
  | .getter .. => .loose

-- Reserve slot 2 for a function in either variant. No call to it is permitted.
def initial : Heap Unit := ⟨[{},normalObject,{}],()⟩

def hooks : Hooks Unit := ⟨fun _ _ _ h => (.typeError,h),fun _ i => i == 2⟩

def install (h : Heap Unit) (k : Key) (id : ObjectId) : Option (Heap Unit) := do
  let (.normal (.object 1),t) ← defineProperty .object hooks h 3 (.object 1) k (.object id) | none
  return t

def Installed (h : Heap Unit) (k : Key) (id : ObjectId) (t : Heap Unit) : Prop :=
  ∃ d s before after, Objects.Properties.toDescriptor hooks h 3 (.object id) = some (.normal d,s) ∧
    d.valid = true ∧ s.node 1 = some before ∧ Objects.Properties.Applied before k d after ∧
    t.node 1 = some after ∧ t = s.setNode 1 after

theorem installed {h k id t} (ok : install h k id = some t) : Installed h k id t := by
  unfold install at ok
  obtain ⟨⟨c,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal x =>
    cases x with
    | object i =>
      match i with
      | 1 =>
        cases rest
        exact Objects.Properties.successful_definition ran
      | 0 | _+2 => cases rest
    | _ => cases rest
  | _ => cases rest

def getterWorld (p : Setup) : Heap Unit := ⟨[{},normalObject,{},p.literal],()⟩

def prepare (k : Key) (p : Setup) : Option (Heap Unit) :=
  match p with
  | .assigned n .. => PlainReceiver.wrote hooks.call initial 1 k (num n) 3
  | .getter .. => install (getterWorld p) k 3

def Prepared (k : Key) (p : Setup) (h : Heap Unit) : Prop :=
  match p with
  | .assigned n .. => Set hooks.call initial 1 k (num n) (.object 1) 3 (.normal true,h)
  | .getter .. => Installed (getterWorld p) k 3 h

theorem prepared {k p h} (ok : prepare k p = some h) : Prepared k p h := by
  cases p with
  | assigned => exact PlainReceiver.wrote_iff.mp ok
  | getter => exact installed ok

def argument (p : Setup) (a : Copy Unit) : ObjectId × Heap Unit :=
  match p with
  | .assigned .. => a.heap.allocate p.literal
  | .getter .. => (3,a.heap)

end JsProof.Test262.DescriptorRepeat
