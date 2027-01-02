import FlowClassRegExpSlot

/-! Generic entry on any receiver. Intrinsic exec requires a matcher
    before ToString. Test requires an object before ToString and then
    resolves its current exec, including a possible user override. -/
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

def execValue (m : PatternActions.Methods S Q R) (ops : RegExpUnit.Ops S)
    (slots : RegExpCore.Slots) (v arg : Objects.Value) : Code S Q R RegExpCore.AnswerId :=
  match v with
  | .object i => match slots i with
    | some code => next (PatternActions.text m.conversion ops.strings arg) fun s =>
        PatternActions.builtin m ops code i s
    | none => .done .typeError
  | _ => .done .typeError

theorem execValue_iff (ok : PatternActions.Models sys m ops) (slots v arg) :
    Implements sys (execValue m ops slots v arg) (fun h => RegExpCore.exec ops slots h v arg) := by
  intro h answer t
  cases v with
  | object i =>
    dsimp only [execValue,RegExpCore.exec]
    cases slots i with
    | none => exact Implements.done _
    | some code =>
      exact chain (PatternActions.text_iff (ops := ops.strings) ok.conversion arg)
        (k := fun s => PatternActions.builtin m ops code i s)
        (g := fun s u => RegExpCore.run ops code u i s)
        (PatternActions.builtin_iff ok code i)
  | _ => exact Implements.done _

def testValue (lib : Methods S Q R) (table : RegExpExec.Ops S)
    (v arg : Objects.Value) : Code S Q R Bool :=
  match v with
  | .object i => test lib table i arg
  | _ => .done .typeError

theorem testValue_iff {lib : Methods S Q R} {table : RegExpExec.Ops S}
    (ok : Models sys lib table) (v arg) :
    Implements sys (testValue lib table v arg) (fun h => RegExpUnit.test table h v arg) := by
  cases v with
  | object i => exact test_iff ok i arg
  | _ => exact Implements.done _

end JsProof.Flow.PatternProtocol
