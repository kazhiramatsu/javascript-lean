import Test262DescriptorCallbacksBody

/-! Manufacture the descriptor object and, for defineProperties, its
containing bag. Both paths use ToPropertyDescriptor and the existing
ordinary or escaped-arguments definition operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorCallbacks
open Objects
open DescriptorScripts (Store State V)

inductive Origin where
  | named (x : String)
  | inline (body : Method)
  deriving Repr, Lean.ToExpr

structure Definition where
  many : Bool
  receiver : String
  key : Values.Text
  setter : Bool
  source : Origin
  deriving Repr, Lean.ToExpr

inductive Statement where
  | init (x : String) (e : DescriptorScripts.Expr)
  | method (x : String) (body : Method)
  | install (d : Definition)
  | write (name : String) (key rhs : DescriptorScripts.Expr)
  | check (test : DescriptorScripts.Expr)
  | same (negate : Bool) (actual expected : DescriptorScripts.Expr)
  deriving Repr, Lean.ToExpr

def allocate (w : World) (m : Method) : Option (ObjectId × World) := do
  let (.normal (.object fn),t) := DescriptorScripts.closure w.heap .opaqueFunction | none
  return (fn,⟨t,(fn,m)::w.methods⟩)

def reference (w : World) : Origin → Option (ObjectId × World)
  | .inline m => allocate w m
  | .named x => do
    let .object i ← DescriptorScripts.lookup w.heap x | none
    guard (w.methods.lookup i).isSome
    return (i,w)

def target (h : Store) (name : String) (k : Key) : Option ObjectId := do
  let .object i ← DescriptorScripts.lookup h name | none
  guard ((DescriptorScripts.ordinary h i || h.extra.argumentObjects.contains i) &&
    DescriptorScripts.accessible h i k)
  return i

def define (h : Store) (d : Definition) (i fn : ObjectId) : Option (Outcome State V) :=
  let field := if d.setter then Objects.Properties.Field.setter else Objects.Properties.Field.getter
  let (a,t) := h.allocate (DescriptorScripts.normalObject.put field.key (.fresh (.object fn)))
  if d.many then
    let (bag,u) := t.allocate (DescriptorScripts.normalObject.put (.string d.key) (.fresh (.object a)))
    DescriptorScripts.defineSeveral u (.object i) (.object bag)
  else DescriptorScripts.defineSingle t false (.object i) (.primitive (.text d.key)) (.object a)

def install (w : World) (d : Definition) : Option World := do
  let i ← target w.heap d.receiver (.string d.key)
  let (fn,u) ← reference w d.source
  let (result,t) ← define u.heap d i fn
  guard (result == .normal (.object i) && !t.extra.invalid)
  return ⟨t,u.methods⟩

def Installed (w : World) (d : Definition) (v : World) : Prop :=
  ∃ i fn u t, target w.heap d.receiver (.string d.key) = some i ∧
    reference w d.source = some (fn,u) ∧
    define u.heap d i fn = some (.normal (.object i),t) ∧
    t.extra.invalid = false ∧ v = ⟨t,u.methods⟩

theorem installed {w v : World} {d : Definition} (ok : install w d = some v) :
    Installed w d v := by
  obtain ⟨i,receiver,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨fn,u⟩,known,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨result,t⟩,defined,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨checked,out⟩ := DescriptorScripts.guard_then.mp last
  obtain ⟨same,valid⟩ := Bool.and_eq_true_iff.mp checked
  rw [Bool.not_eq_true'] at valid
  cases out
  exact ⟨i,fn,u,t,receiver,known,by rw [eq_of_beq same] at defined;exact defined,valid,rfl⟩

theorem installed_iff {w v : World} {d : Definition} :
    install w d = some v ↔ Installed w d v := by
  refine ⟨installed,?_⟩
  rintro ⟨i,fn,u,t,receiver,known,defined,valid,rfl⟩
  refine Assign.bind_some_iff.mpr ⟨i,receiver,Assign.bind_some_iff.mpr
    ⟨(fn,u),known,Assign.bind_some_iff.mpr ⟨(.normal (.object i),t),defined,
    DescriptorScripts.guard_then.mpr ⟨?_,rfl⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,by rw [Bool.not_eq_true']; exact valid⟩

end JsProof.Test262.DescriptorCallbacks
