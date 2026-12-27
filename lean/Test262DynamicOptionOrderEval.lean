import Test262DynamicOptionOrderArray
import Test262DynamicOptionDispatch
import Test262NumberText

/-!
Each push returns its new length. The second operand is a comma expression, discarding the second length but retaining its write. Allocate the import capability only after both operands. Convert the saved first value through the binary64 number renderer and pass the resulting key into EvaluateImportCall.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Order
open Values
open Objects.Assign (bind_some_iff)

structure Operands where
  first : Number
  options : Options
  log : Store
  deriving Repr

def operands (x y : Text) : Option Operands := do
  let (n,t) ← push initial x
  let (_,u) ← push t y
  return ⟨n,.raw (.scalar .undef),u⟩

theorem ordered (x y : Text) :
    operands x y = some ⟨.ofNat 1,.raw (.scalar .undef),two x y⟩ := by
  unfold operands
  rw [push_first]
  change (push (one x) y >>= _) = _
  rw [push_next]
  rfl

theorem spelling : NumberText.render (.ofNat 1) = some (ascii "1") := by kernel_rfl

structure CallState where
  tasks : Async.State Unit := {}
  log : Store
  deriving Repr

def allocate (args : Operands) : CallState :=
  {tasks := ({} : Async.State Unit).alloc, log := args.log}

def request (args : Operands) : Option (Text × CallState) := do
  let state := allocate args
  let key ← NumberText.render args.first
  let (.request text [],[]) ← DynamicOption.options args.options key (realm args.options) | none
  return (text,state)

def after (x y : Text) := allocate ⟨.ofNat 1,.raw (.scalar .undef),two x y⟩

theorem issued (x y : Text) :
    operands x y >>= request = some (ascii "1",after x y) := by
  rw [ordered,Option.bind_eq_bind,Option.bind_some]
  unfold request
  dsimp only
  rw [spelling]
  rfl

theorem pending (x y : Text) :
    (after x y).tasks.lookup 0 = some (.pending []) ∧ (after x y).tasks.fresh = 1 :=
  ⟨rfl,rfl⟩

def lookup (h : Store) (k : Objects.Key) : Option Datum := do
  let some (.normal (.primitive d),_) := Objects.get unavailable h 0 k (.object 0) 1 | none
  return d

structure Log (h : Store) (a b : Text) : Prop where
  length : lookup h Objects.Assign.lengthKey = some (.number (.ofNat 2))
  first : lookup h (Objects.Assign.indexKey 0) = some (.text a)
  second : lookup h (Objects.Assign.indexKey 1) = some (.text b)

theorem final_log (x y : Text) : Log (after x y).log x y := by
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.DynamicOption.Order
