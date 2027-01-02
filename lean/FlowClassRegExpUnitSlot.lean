import FlowClassRegExpUnitAction

/-! Dynamic RegExpExec dispatch for one-unit matchers. The
    custom callable path remains available when the method is replaced. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SingleUnit
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpUnit (Ops Position Answer)
open PatternActions (Methods Models)
variable {S Q R W : Type} {sys : System (Heap S) Q R} {vm : System W Q R}
variable {m : Methods S Q R} {ops : Ops S}

def bySlot (m : PatternActions.Methods S Q R) (ops : RegExpUnit.Ops S)
    (slots : RegExpUnit.Slots) (i : ObjectId) (s : Text) : Code S Q R (Option ObjectId) :=
  match slots i with
  | some p => run m ops p i s
  | none => .done .typeError

theorem bySlot_iff (ok : PatternActions.Models sys m ops) (slots i s) :
    Implements sys (bySlot m ops slots i s) (fun h => RegExpUnit.builtin ops slots h i s) := by
  intro h answer t
  dsimp only [bySlot,RegExpUnit.builtin]
  cases slots i with
  | some p => exact run_iff ok p i s
  | none => exact Implements.done _

def invoke (m : PatternActions.Methods S Q R) (ops : RegExpUnit.Ops S)
    (slots : RegExpUnit.Slots) (fn : ObjectId) (v recv : Objects.Value)
    (args : List Objects.Value) : Code S Q R Objects.Value :=
  if v = .object fn then
    match recv,args with
    | .object i,[.primitive (.text s)] =>
      next (bySlot m ops slots i s) fun a => .done (.normal (RegExpUnit.external a))
    | _,_ => .blocked "unsupported builtin call"
  else m.conversion.call v recv args

theorem invoke_iff (ok : PatternActions.Models sys m ops) (slots fn v recv args) :
    Implements sys (invoke m ops slots fn v recv args)
      (fun h => RegExpUnit.invoke ops slots fn h v recv args) := by
  intro h answer t
  dsimp only [invoke,RegExpUnit.invoke]
  by_cases yes : v = .object fn
  · rw [ite_eq_left yes,ite_eq_left yes]
    rcases recv with _|i|_ <;> try exact Implements.blocked _
    rcases args with _|⟨a,tail⟩ <;> try exact Implements.blocked _
    rcases a with (_|_|_|_|s|_)|_|_ <;> try exact Implements.blocked _
    cases tail <;> try exact Implements.blocked _
    exact chain (bySlot_iff ok slots i _)
      (g := fun a h => some (Objects.Completion.normal (RegExpUnit.external a),h))
      (fun _ => Implements.done _)
  rw [ite_eq_right yes,ite_eq_right yes]
  exact ok.conversion.call v recv args

def install (m : PatternActions.Methods S Q R) (ops : RegExpUnit.Ops S)
    (slots : RegExpUnit.Slots) (fn : ObjectId) : PatternProtocol.Methods S Q R where
  conversion := { m.conversion with
    callable := fun h v => decide (v = .object fn) || m.conversion.callable h v
    call := invoke m ops slots fn }
  getter := m.getter
  builtin := bySlot m ops slots

theorem installed (ok : PatternActions.Models sys m ops) (slots fn) :
    PatternProtocol.Models sys (install m ops slots fn) (RegExpUnit.dispatch ops slots fn) := by
  refine ⟨⟨ok.conversion.get,?_,invoke_iff ok slots fn⟩,ok.getter,bySlot_iff ok slots⟩
  intro h v
  dsimp only [install,RegExpUnit.dispatch]
  rw [ok.conversion.callable]

end JsProof.Flow.SingleUnit
