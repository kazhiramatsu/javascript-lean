import Test262TypedArrayWriteDefine
import Test262TypedArrayWriteSet
import Test262Reflexivity

/-! A length-tracking Int8Array with a potentially abrupt coercion.
Observe both receivers, byte effects, conversion count and final capacity.
Only the projection of the backing store visible through the view matters. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayWrite.Cases
open Objects TypedArrays DataViews

inductive Mode where
  | direct | other | primitive | define | blocked

inductive Effect where
  | number | big | detach | abrupt | raise | grow | shrink

inductive Size where
  | off | zero | one

inductive Result where
  | passed | denied | raised | type

def Size.cap : Size → Capacity
  | .off => .detached
  | .zero => .live 0
  | .one => .live 1

def Result.value : Result → Objects.Completion Bool
  | .passed => .normal true
  | .denied => .normal false
  | .raised => .throwValue (.object 2)
  | .type => .typeError

def hook (effect : Effect) : Primitive Nat := fun id s => do
  guard (id == 2)
  let cap := match effect with
    | .detach | .abrupt => Capacity.detached
    | .grow => .live 1
    | .shrink => .live 0
    | _ => s.capacity
  let out := match effect with
    | .raise | .abrupt => Objects.Completion.throwValue (.object id)
    | .big => .normal (.big 11)
    | _ => .normal (.number (.ofNat 100))
  return (out,{s with capacity := cap,heap := {s.heap with extra := s.heap.extra + 1}})

def layout : Layout := ⟨0,⟨.int8,3,0,none⟩,true⟩

def run (m : Mode) (effect : Effect) (key : Key) (sz : Size) : Option (Outcome Nat Bool) :=
  let s : State Nat := ⟨sz.cap,zeros,⟨[{}, {prototype := some 0},{},{}],0⟩⟩
  let set := setIndexed (hook effect) (fun _ _ _ h => (.typeError,h)) layout s key (.object 2)
  let define := defineIndexed (hook effect) layout s key
  match m with
  | .direct => set (.object 0)
  | .other => set (.object 1)
  | .primitive => set (.primitive (.flag true))
  | .define => define {value := some (.object 2)}
  | .blocked => define {value := some (.object 2),enumerable := some false}

def probe (m : Mode) (effect : Effect) (label : String) (initial : Size) (result : Result)
    (count : Nat) (final : Size) (cell : Nat) (stored : Bool) : Bool :=
  let key := Key.string (Assignments.ascii label)
  match run m effect key initial with
  | none => false
  | some (answer,s) =>
    let desc := match final with
      | .one => some (.fresh (.primitive (.number (.ofNat cell))))
      | _ => none
    let other := (s.heap.node 1).bind (·.own key)
    let expected := if stored then some (Descriptor.fresh (.object 2)) else none
    decide (answer = result.value ∧ s.heap.extra = count ∧ s.capacity = final.cap ∧
      (layout.snapshot s).descriptor .posZero = desc ∧ other = expected)

theorem converted : probe .direct .number "0" .one .passed 1 .one 100 false = true := by kernel_rfl
theorem miss : probe .direct .number "9" .one .passed 1 .one 0 false = true := by kernel_rfl
theorem throw_missing : probe .direct .raise "-0" .one .raised 1 .one 0 false = true := by kernel_rfl
theorem throw_detached : probe .direct .raise "0" .off .raised 1 .off 0 false = true := by kernel_rfl
theorem wrong_kind : probe .direct .big "0" .off .type 1 .off 0 false = true := by kernel_rfl
theorem detach : probe .direct .detach "0" .one .passed 1 .off 0 false = true := by kernel_rfl
theorem detach_throw : probe .direct .abrupt "0" .one .raised 1 .off 0 false = true := by kernel_rfl
theorem growth : probe .direct .grow "0" .zero .passed 1 .one 100 false = true := by kernel_rfl
theorem shrink : probe .direct .shrink "0" .one .passed 1 .zero 0 false = true := by kernel_rfl
theorem inherits : probe .other .raise "0" .one .passed 0 .one 0 true = true := by kernel_rfl
theorem inherited_miss : probe .other .raise "8" .one .passed 0 .one 0 false = true := by kernel_rfl
theorem inherited_negzero : probe .other .raise "-0" .one .passed 0 .one 0 false = true := by kernel_rfl
theorem other_detached : probe .other .raise "0" .off .passed 0 .off 0 false = true := by kernel_rfl
theorem primitive_valid : probe .primitive .number "0" .one .denied 0 .one 0 false = true := by kernel_rfl
theorem primitive_invalid : probe .primitive .raise "0" .off .passed 0 .off 0 false = true := by kernel_rfl
theorem blocked : probe .blocked .raise "0" .one .denied 0 .one 0 false = true := by kernel_rfl
theorem define_ok : probe .define .number "0" .one .passed 1 .one 100 false = true := by kernel_rfl
theorem define_no : probe .define .raise "8" .one .denied 0 .one 0 false = true := by kernel_rfl
theorem define_detached : probe .define .big "0" .off .denied 0 .off 0 false = true := by kernel_rfl
theorem define_shrink : probe .define .shrink "0" .one .passed 1 .zero 0 false = true := by kernel_rfl
theorem define_grow : probe .define .grow "0" .zero .denied 0 .zero 0 false = true := by kernel_rfl
theorem define_throw : probe .define .abrupt "0" .one .raised 1 .off 0 false = true := by kernel_rfl

end JsProof.Test262.TypedArrayWrite.Cases

#print axioms JsProof.Test262.TypedArrayWrite.Cases.converted
#print axioms JsProof.Test262.TypedArrayWrite.Cases.miss
#print axioms JsProof.Test262.TypedArrayWrite.Cases.throw_missing
#print axioms JsProof.Test262.TypedArrayWrite.Cases.throw_detached
#print axioms JsProof.Test262.TypedArrayWrite.Cases.wrong_kind
#print axioms JsProof.Test262.TypedArrayWrite.Cases.detach
#print axioms JsProof.Test262.TypedArrayWrite.Cases.detach_throw
#print axioms JsProof.Test262.TypedArrayWrite.Cases.growth
#print axioms JsProof.Test262.TypedArrayWrite.Cases.shrink
#print axioms JsProof.Test262.TypedArrayWrite.Cases.inherits
#print axioms JsProof.Test262.TypedArrayWrite.Cases.inherited_miss
#print axioms JsProof.Test262.TypedArrayWrite.Cases.inherited_negzero
#print axioms JsProof.Test262.TypedArrayWrite.Cases.other_detached
#print axioms JsProof.Test262.TypedArrayWrite.Cases.primitive_valid
#print axioms JsProof.Test262.TypedArrayWrite.Cases.primitive_invalid
#print axioms JsProof.Test262.TypedArrayWrite.Cases.blocked
#print axioms JsProof.Test262.TypedArrayWrite.Cases.define_ok
#print axioms JsProof.Test262.TypedArrayWrite.Cases.define_no
#print axioms JsProof.Test262.TypedArrayWrite.Cases.define_detached
#print axioms JsProof.Test262.TypedArrayWrite.Cases.define_shrink
#print axioms JsProof.Test262.TypedArrayWrite.Cases.define_grow
#print axioms JsProof.Test262.TypedArrayWrite.Cases.define_throw
