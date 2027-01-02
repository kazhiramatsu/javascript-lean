import FlowClassRegExpProtocol

/-! Install RegExpBuiltinExec in the ordinary call table. A dynamic
    invocation checks the method identity, receiver, argument list and
    receiver slot before reaching the common matcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternProtocol
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : PatternActions.Methods S Q R} {ops : RegExpUnit.Ops S}

def bySlot (m : PatternActions.Methods S Q R) (ops : RegExpUnit.Ops S)
    (slots : RegExpCore.Slots) (i : ObjectId) (s : Text) : Code S Q R (Option ObjectId) :=
  match slots i with
  | some p => PatternActions.builtin m ops p i s
  | none => .done .typeError

theorem bySlot_iff (ok : PatternActions.Models sys m ops) (slots i s) :
    Implements sys (bySlot m ops slots i s) (fun h => RegExpCore.builtin ops slots h i s) := by
  intro h answer t
  dsimp only [bySlot,RegExpCore.builtin]
  cases slots i with
  | some p => exact PatternActions.builtin_iff ok p i s
  | none => exact Implements.done _

def invoke (m : PatternActions.Methods S Q R) (ops : RegExpUnit.Ops S)
    (slots : RegExpCore.Slots) (fn : ObjectId) (v recv : Objects.Value)
    (args : List Objects.Value) : Code S Q R Objects.Value :=
  if v = .object fn then
    match recv,args with
    | .object i,[.primitive (.text s)] =>
      next (bySlot m ops slots i s) fun a => .done (.normal (RegExpUnit.external a))
    | _,_ => .blocked "unsupported builtin call"
  else m.conversion.call v recv args

theorem invoke_iff (ok : PatternActions.Models sys m ops) (slots fn v recv args) :
    Implements sys (invoke m ops slots fn v recv args)
      (fun h => RegExpCore.invoke ops slots fn h v recv args) := by
  intro h answer t
  dsimp only [invoke,RegExpCore.invoke]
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
    (slots : RegExpCore.Slots) (fn : ObjectId) : Methods S Q R where
  conversion := { m.conversion with
    callable := fun h v => decide (v = .object fn) || m.conversion.callable h v
    call := invoke m ops slots fn }
  getter := m.getter
  builtin := bySlot m ops slots

theorem installed (ok : PatternActions.Models sys m ops) (slots fn) :
    Models sys (install m ops slots fn) (RegExpCore.dispatch ops slots fn) := by
  refine ⟨⟨ok.conversion.get,?_,invoke_iff ok slots fn⟩,ok.getter,bySlot_iff ok slots⟩
  intro h v
  dsimp only [install,RegExpCore.dispatch]
  rw [ok.conversion.callable]

end JsProof.Flow.PatternProtocol
