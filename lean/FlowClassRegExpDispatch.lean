import FlowClassRegExpSelect

/-! IsRegExp precedes the constructor identity check. Only a
    function call with undefined flags can return the old receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternDispatch
open Objects
open RegExpConstructor (Ops)
open RegExpDispatch (Slots Mode Choice text)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Dispatcher S Q R} {ops : Ops S}

def choice (m : Dispatcher S Q R) (ops : Ops S) (slots : Slots)
    (i : ObjectId) (f v : Objects.Value) : Code S Q R Choice :=
  if v = .object ops.ctor then .done (.normal (.reuse i))
  else copy m ops slots i true f

theorem choice_iff (ok : Dispatches sys m ops.getter) (slots i f v) :
    Implements sys (choice m ops slots i f v) (RegExpDispatch.choose ops slots i f v) := by
  intro h out t
  rw [choice,RegExpDispatch.choose]
  by_cases eq : v = .object ops.ctor
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact Implements.done _
  rw [ite_eq_right eq,ite_eq_right eq]
  exact copy_iff (ops := ops) ok _ _ _ _

def gate (m : Dispatcher S Q R) (ops : Ops S) (slots : Slots) (mode : Mode)
    (i : ObjectId) (f : Objects.Value) (rx : Bool) :=
  if mode = .call ∧ rx = true ∧ f = .undef then
    next (read m ops i SpeciesConstructor.ctorKey) (choice m ops slots i f)
  else copy m ops slots i rx f

theorem gate_iff (ok : Dispatches sys m ops.getter) (slots mode i f rx) :
    Implements sys (gate m ops slots mode i f rx) (RegExpDispatch.gate ops slots mode i f rx) := by
  intro h out t
  rw [gate,RegExpDispatch.gate]
  by_cases shortcut : mode = .call ∧ rx = true ∧ f = .undef
  · rw [ite_eq_left shortcut,ite_eq_left shortcut]
    exact chain (OrdinaryAccess.get_iff ok _ _ _ _) (choice_iff (ops := ops) ok _ _ _)
  rw [ite_eq_right shortcut,ite_eq_right shortcut]
  exact copy_iff (ops := ops) ok _ _ _ _

def dispatch (m : Dispatcher S Q R) (ops : Ops S) (slots : Slots)
    (probe : Code S Q R Bool) (mode : Mode) (i : ObjectId) (f : Objects.Value) :=
  next probe (gate m ops slots mode i f)

theorem dispatch_iff (ok : Dispatches sys m ops.getter) (slots) {probe : Code S Q R Bool}
    (mode i f) (check : Implements sys probe (fun h => ops.strings.isRegExp h (.object i)))
    {h out t} :
    Runs sys (dispatch m ops slots probe mode i f) h out t ↔
      RegExpDispatch.Ran ops slots mode h i f (out,t) :=
  (chain check (gate_iff (ops := ops) ok slots mode i f)).trans RegExpDispatch.run_iff

theorem reuse {i h} :
    Runs sys (choice m ops slots i f (.object ops.ctor)) h (.normal (.reuse i)) h := by
  rw [choice,ite_eq_left rfl]
  exact .done

end JsProof.Flow.PatternDispatch
