import Test262StringReplaceConstructSource

/-! Install Function beside the String library and keep the
uninitialized var binding visible before its textual declaration.
A new dynamic function does not capture this Script's locals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup)

def ctor := StringPatternBorrow.initial.nodes.length
def iterator := ctor+1

def initial : World :=
  let h := StringPatternBorrow.initial
  let g := (h.node globalId).getD {}
  let root := g.put (key "Function") (BoxedBrand.link ctor)
  let extended := h.setNode globalId root
  {extended with nodes := extended.nodes ++ [
    GeneratorMeta.fn functionPrototype "Function" 1 [GeneratorMeta.link functionPrototype false],
    GeneratorMeta.fn functionPrototype "values" 0]}

def functionBinding : Lookup := ⟨globalId,key "Function",.object ctor⟩
def functionPrototypeBinding : Lookup := ⟨ctor,key "prototype",.object functionPrototype⟩

theorem available : functionBinding.Read initial ∧ functionPrototypeBinding.Read initial :=
  ⟨RegExpMatch.Lookup.read rfl,RegExpMatch.Lookup.read rfl⟩

inductive Pattern where
  | value (d : Datum)
  | name (id : String)
  deriving Lean.ToExpr

def root := (initial.node globalId).getD {}
def declare (name : String) := TopLevel.globalWrite ⟨root,[]⟩ (key name) .undef

def start : Pattern → Option World
  | .value _ => some initial
  | .name id => do
    guard (StringPatternDirect.available initial id)
    return initial.setNode globalId (declare id).target

inductive Started : Pattern → World → Prop where
  | value : Started (.value d) initial
  | name {id : String} :
      (∀ strict, (TopLevel.Env.mk root []).declare (.script strict) (key id) .variable =
        some (declare id)) →
      Started (.name id) (initial.setNode globalId (declare id).target)

theorem started (ok : start p = some h) : Started p h := by
  cases p with
  | value => cases ok; exact .value
  | name id =>
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp ok
    have fresh : root.own (key id) = none ∧ root.extensible = true :=
      of_decide_eq_true (GeneratorMeta.guarded yes)
    cases done
    exact .name (fun strict =>
      TopLevel.declare_script (env := ⟨root,[]⟩) rfl fresh.1 fresh.2 strict)

def first (h : World) : Pattern → Option Objects.Value
  | .value d => some (.primitive d)
  | .name id => do
    guard ((StringReplacePlain.binding id .undef).check h)
    return .undef

inductive First (h : World) : Pattern → Objects.Value → Prop where
  | value : First h (.value d) (.primitive d)
  | name {id : String} : (StringReplacePlain.binding id .undef).Read h →
      First h (.name id) .undef

theorem first_ok (ok : first h p = some q) : First h p q := by
  cases p with
  | value => cases ok;exact .value
  | name =>
    obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .name (RegExpMatch.Lookup.read (GeneratorMeta.guarded seen))

end JsProof.Test262.StringReplaceConstruct
