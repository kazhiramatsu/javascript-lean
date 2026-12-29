import Test262IntegrityPatchTrap

/-! The getter and setter are separate method definitions for a
single name. Installation of the setter retains the earlier getter.
The data property is written first but the symbol key is visited last. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntegrityPatch
open Objects
open Objects.Properties (Fields Field)
open IntegrityHandler (plain target proxy root)
open Values (Text)

structure Subject where
  name : Text
  value : Nat
  level : Integrity.Level
  deriving Repr, Lean.ToExpr

def symbol := Key.symbol 0
def Subject.key (s : Subject) := Key.string s.name
def Subject.data (s : Subject) := Descriptor.fresh (ProxyKeyOrder.numeric s.value)
def accessor := Descriptor.accessor (some getter) (some setter) true true

def first : Fields :=
  {getter := some (some getter), enumerable := some true, configurable := some true}

def second : Fields :=
  {setter := some (some setter), enumerable := some true, configurable := some true}

def literal (s : Subject) : Option Object := do
  let obj ← Objects.Properties.define plain symbol (.full s.data)
  let tmp ← Objects.Properties.define obj s.key first
  Objects.Properties.define tmp s.key second

def Initialized (s : Subject) (o : Object) :=
  ∃ obj tmp, Objects.Properties.Applied plain symbol (.full s.data) obj ∧
    Objects.Properties.Applied obj s.key first tmp ∧
    Objects.Properties.Applied tmp s.key second o

theorem initialized {s : Subject} {o : Object} (ok : literal s = some o) :
    Initialized s o := by
  unfold literal at ok
  obtain ⟨a,first,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,second,done⟩ := Assign.bind_some_iff.mp more
  exact ⟨a,b,Objects.Properties.define_iff.mp first,
    Objects.Properties.define_iff.mp second,Objects.Properties.define_iff.mp done⟩

def initial (o : Object) : World :=
  ⟨IntegrityHandler.nodes .define o ++ [plain,{},{}],()⟩

def firstId := 8
def secondId := 9

def Subject.log (s : Subject) :=
  (plain.put s.key (.fresh (.object firstId))).put symbol (.fresh (.object secondId))

def final (s : Subject) (o : Object) : World :=
  ⟨IntegrityHandler.nodes .define (Integrity.protect s.level o) ++
    [s.log,{}, {},material (Integrity.patch s.level accessor),
      material (Integrity.patch s.level s.data)],()⟩

def ready (s : Subject) (o : Object) :=
  o.own symbol = some s.data ∧ o.own s.key = some accessor ∧ o.ownKeys = [s.key,symbol]

def Run (s : Subject) (o : Object) :=
  Initialized s o ∧ ready s o ∧
    Integrity.Runs ops (initial o) proxy (.set s.level) (.normal true,final s o) ∧
    Integrity.apply ops (initial o) (.object proxy) (.set s.level) =
      some (.normal (.object proxy),final s o)

def execute (s : Subject) : Option Object := do
  let o ← literal s
  guard (decide (o.own symbol = some s.data ∧ o.own s.key = some accessor ∧
    o.ownKeys = [s.key,symbol]))
  guard (decide (Integrity.run ops (initial o) proxy (.set s.level) =
    some (.normal true,final s o)))
  return o

theorem executed {s : Subject} {o : Object} (ok : execute s = some o) : Run s o := by
  obtain ⟨obj,created,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨shape,more⟩ := DescriptorScripts.guard_then.mp more
  obtain ⟨done,eq⟩ := DescriptorScripts.guard_then.mp more
  cases eq
  have run := of_decide_eq_true done
  have installed := of_decide_eq_true shape
  exact ⟨initialized created,installed,Integrity.run_iff.mp run,
    by rw [Integrity.apply,run];rfl⟩

theorem preserved {s : Subject} {o : Object} (ok : Run s o) :
    (Integrity.protect s.level o).own s.key =
      some (.accessor (some getter) (some setter) true false) ∧
    (Integrity.protect s.level o).own symbol = some (Integrity.restrict s.level s.data) ∧
    (final s o).node saved = some s.log ∧
    (final s o).node firstId = some (material Integrity.fixed) ∧
    (final s o).node secondId = some (material (Integrity.patch s.level s.data)) := by
  rw [Integrity.own,ok.2.1.2.1,Integrity.own,ok.2.1.1]
  cases level : s.level <;> cases s <;> cases level <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem data_writable (v : Objects.Value) :
    (material (Integrity.patch .sealed (.fresh v))).own Field.writable.key = none ∧
    (material (Integrity.patch .frozen (.fresh v))).own Field.writable.key =
      some (.fresh (.primitive (.flag false))) := ⟨rfl,rfl⟩

theorem absent_accessors (level : Integrity.Level) :
    (material (Integrity.patch level accessor)).own Field.getter.key = none ∧
    (material (Integrity.patch level accessor)).own Field.setter.key = none ∧
    (material (Integrity.patch level accessor)).own Field.writable.key = none ∧
    (material (Integrity.patch level accessor)).own Field.configurable.key =
      some (.fresh (.primitive (.flag false))) := by
  cases level <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.IntegrityPatch
