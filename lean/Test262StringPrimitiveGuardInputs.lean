import Test262StringPrimitiveGuardInstall
import Test262ObjectBoxValues
import ObjectStringPrimitiveForm

/-! A dense input row selects a primitive, its corresponding prototype
and either a shared Boolean expectation or its own UTF-16 string.
The success diagnostic evaluates typeof on the same primitive. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringPrimitiveGuard
open Values (Datum Text)
open Objects
open Objects.Strings
open StringScripts (World codec wrapperPrototype)

inductive Family where
  | boolean | number | bigint
  deriving Lean.ToExpr

def Family.id : Family → ObjectId
  | .boolean => 7
  | .number => 10
  | .bigint => 16

def Family.accepts : Family → Datum → Bool
  | .boolean,.flag _ | .number,.number _ | .bigint,.big _ => true
  | _,_ => false

def Family.label : Family → Text
  | .boolean => Assignments.ascii "boolean"
  | .number => Assignments.ascii "number"
  | .bigint => Assignments.ascii "bigint"

def Valid (f : Family) (d : Datum) :=
  nullish (.primitive d) = false ∧
    wrapperPrototype (.primitive d) = some f.id ∧
    ∀ h : ObjectBox.World, ObjectBox.typeof h (.primitive d) = .primitive (.text f.label)

theorem valid {f : Family} (ok : f.accepts d = true) : Valid f d := by
  cases f <;> cases d <;> first | exact ⟨rfl,rfl,fun _ => rfl⟩ | cases ok

theorem home (f : Family) :
    ∃ o, StringScripts.initial.node f.id = some o ∧
      o.own Conversion.toStringKey = some (BoxedBrand.link (f.id+2)) := by
  cases f <;> exact ⟨_,rfl,rfl⟩

theorem symbol_home (id : SymbolId) :
    wrapperPrototype (.symbol id) = some 19 ∧
    ∃ o, StringScripts.initial.node 19 = some o ∧
      o.own Conversion.toStringKey = some (BoxedBrand.link 21) := ⟨rfl,_,rfl,rfl⟩

structure Template where
  before : Text
  after : Text
  deriving Lean.ToExpr

def Template.fill (m : Template) (f : Family) := m.before ++ f.label ++ m.after

structure Row where
  input : Datum
  expected : Datum
  family : Family
  deriving Lean.ToExpr

structure Program where
  method : Form
  rows : List Row
  message : Template
  symbolMessage : Text
  deriving Lean.ToExpr

def Insulated (m : Form) (d expected : Datum) (s : Text) :=
  codec.render d = some s ∧ Text.Representable s ∧ m.Answer s expected ∧
    ∀ (ops : Ops StringScripts.State) (h : World), ops.codec = codec →
      Executes ops h (m.plan (.primitive d) [])
        ⟨.normal expected,h,[.text (.primitive d) (.normal s)]⟩

theorem insulated {m : Form} (ok : Valid family d) (hit : codec.render d = some s)
    (allowedText : allowed s = true) (same : Harness.same (m.answer s) expected = true) :
    Insulated m d expected s := by
  have eq := (Harness.same_iff ..).mp same
  have valid := allowed_iff.mp allowedText
  refine ⟨hit,valid,Form.answer_iff.mp eq,?_⟩
  intro ops h agrees
  rw [← eq]
  exact Form.primitive _ _ _ ok.1 (by rw [agrees];exact hit) valid

end JsProof.Test262.StringPrimitiveGuard
