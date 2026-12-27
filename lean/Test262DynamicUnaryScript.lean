import Test262DynamicUnaryDelivery
import Test262DynamicUnaryRead

/-!
Evaluation and GetValue precede allocating the import capability. Store the operand as well as the converted request name. The first deletion removes the configured own property and the final delete sees a value. The last expression leaves a fresh pending promise as Script result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUnary
open Values
open DynamicActive (Tasks)
open DynamicActive.Intrinsic (ascii key)
open Objects.Assign (bind_some_iff)

structure Request where
  id : Nat
  operand : Objects.Value
  name : Text
  attributes : List (Text × Text) := []
  deriving Repr

structure State where
  heap : Store
  tasks : Tasks := {}
  sent : List Request := []
  value : Async.Value := .scalar .undef
  deriving Repr

def holder (b : Binding) : Objects.Object :=
  ({prototype := some 1} : Objects.Object).put (key b.field)
    (.fresh (.primitive (.number (.ofNat b.n))))

def initial (b : Binding) : State := ⟨⟨[holder b,{}],()⟩,{},[],.scalar .undef⟩

def cleared (b : Binding) : Store :=
  (initial b).heap.setNode 0 ((holder b).erase (key b.field))

def post (h : Store) (s : State) (v : Objects.Value) : Option State := do
  let i := s.tasks.fresh
  let t := s.tasks.alloc
  let path ← stringify v
  pure ⟨h,t,s.sent ++ [⟨i,v,path,[]⟩],.promise i⟩

def step (strict : Bool) (b : Binding) (s : State) (e : Term) : Option State := do
  let (rv,h) ← eval strict (key b.field) s.heap e
  let (v,t) ← readValue h rv
  post t s v

def execute (strict : Bool) (b : Binding) : State → List Term → Option State
  | s,[] => some s
  | s,t :: ts => do execute strict b (← step strict b s t) ts

def requests : List Request :=
  [⟨0,.primitive (.flag true),ascii "true",[]⟩,
   ⟨1,.primitive .undef,ascii "undefined",[]⟩,
   ⟨2,.primitive (.text (ascii "object")),ascii "object",[]⟩,
   ⟨3,.primitive (.number .nan),ascii "NaN",[]⟩,
   ⟨4,.primitive (.number .nan),ascii "NaN",[]⟩,
   ⟨5,.primitive (.flag true),ascii "true",[]⟩,
   ⟨6,.primitive (.number (.ofInt (-1))),ascii "-1",[]⟩,
   ⟨7,.primitive (.flag true),ascii "true",[]⟩]

def first (b : Binding) : State :=
  ⟨cleared b,({} : Tasks).alloc,requests.take 1,.promise 0⟩

def awaiting : Tasks := ({} : Tasks).alloc.alloc.alloc.alloc.alloc.alloc.alloc.alloc

def complete (b : Binding) : State :=
  ⟨((cleared b).allocate {prototype := some 1}).2,awaiting,requests,.promise 7⟩

theorem deletion (b : Binding) (strict : Bool) :
    remove strict (initial b).heap (.reference 0 (key b.field)) =
      some (scalar (.flag true),cleared b) ∧
    (cleared b).node 0 = some ((holder b).erase (key b.field)) ∧
    ((holder b).erase (key b.field)).own (key b.field) = none :=
  delete_configurable (o := holder b) (d := .fresh (.primitive (.number (.ofNat b.n))))
    rfl (Objects.Object.own_put ..) rfl strict

theorem started (strict : Bool) (b : Binding) :
    step strict b (initial b) (.unary .delete .property) = some (first b) := by
  have removed : eval strict (key b.field) (initial b).heap (.unary .delete .property) =
      some (scalar (.flag true),cleared b) := (deletion b strict).1
  exact bind_some_iff.mpr ⟨_,removed,rfl⟩

theorem numeric_cases :
    complement .nan = .ofInt (-1) ∧ complement (.ofNat 1) = .ofInt (-2) ∧
    Number.negate (.ofInt (-2)) = .ofNat 2 := ⟨rfl,rfl,rfl⟩

theorem nested_value (strict : Bool) (k : Objects.Key) (h : Store) :
    eval strict k h nested = some (scalar (.flag true),h) := rfl

theorem executed (strict : Bool) (b : Binding) :
    execute strict b (initial b) operands = some (complete b) := by
  unfold operands
  rw [execute]
  exact bind_some_iff.mpr ⟨_,started strict b,rfl⟩

theorem gone (b : Binding) : ∃ o,
    (complete b).heap.node 0 = some o ∧ o.own (key b.field) = none ∧
      o.prototype = (holder b).prototype := by
  have removed := deletion b false
  exact ⟨_,Objects.Heap.allocate_preserves removed.2.1 _,removed.2.2,rfl⟩

end JsProof.Test262.DynamicUnary
