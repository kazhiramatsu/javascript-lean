import FlowClassRegExpSlot
import ObjectRegExpNamedDispatch

/-! Parameterize intrinsic and indirect RegExpExec by a matcher implementation.
    The receiver selects its slot on each access, never the argument or the caller. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternProtocol.Dynamic
open Objects RegExpDynamic
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {A S Q R : Type} {sys : System (Heap S) Q R}
variable {m : PatternActions.Methods S Q R} {ops : RegExpUnit.Ops S}

abbrev Engine (S Q R A : Type) := A → ObjectId → Text → Code S Q R RegExpCore.AnswerId

def RunsEngine (sys : System (Heap S) Q R) (engine : Engine S Q R A) (run : Apply S A)
    (ops : RegExpUnit.Ops S) :=
  ∀ p i s, Implements sys (engine p i s) (fun h => run ops p h i s)

variable {engine : Engine S Q R A} {run : Apply S A}

def bySlot (engine : Engine S Q R A)
    (slots : Slots A) (i : ObjectId) (s : Text) : Code S Q R (Option ObjectId) :=
  match slots i with
  | some p => engine p i s
  | none => .done .typeError

theorem bySlot_iff (runs : RunsEngine sys engine run ops) (slots i s) :
    Implements sys (bySlot engine slots i s) (fun h => RegExpDynamic.builtin run ops slots h i s) := by
  intro h answer t
  dsimp only [bySlot,RegExpDynamic.builtin]
  cases slots i with
  | some p => exact runs p i s
  | none => exact Implements.done _

def invoke (engine : Engine S Q R A) (m : PatternActions.Methods S Q R)
    (slots : Slots A) (fn : ObjectId) (v recv : Objects.Value)
    (args : List Objects.Value) : Code S Q R Objects.Value :=
  if v = .object fn then
    match recv,args with
    | .object i,[.primitive (.text s)] =>
      next (bySlot engine slots i s) fun a => .done (.normal (RegExpUnit.external a))
    | _,_ => .blocked "unsupported builtin call"
  else m.conversion.call v recv args

theorem invoke_iff (ok : PatternActions.Models sys m ops) (runs : RunsEngine sys engine run ops) (slots fn v recv args) :
    Implements sys (invoke engine m slots fn v recv args)
      (fun h => RegExpDynamic.invoke run ops slots fn h v recv args) := by
  intro h answer t
  dsimp only [invoke,RegExpDynamic.invoke]
  by_cases yes : v = .object fn
  · rw [ite_eq_left yes,ite_eq_left yes]
    rcases recv with _|i|_ <;> try exact Implements.blocked _
    rcases args with _|⟨a,tail⟩ <;> try exact Implements.blocked _
    rcases a with (_|_|_|_|s|_)|_|_ <;> try exact Implements.blocked _
    cases tail <;> try exact Implements.blocked _
    exact chain (bySlot_iff runs slots i _)
      (g := fun a h => some (Objects.Completion.normal (RegExpUnit.external a),h))
      (fun _ => Implements.done _)
  rw [ite_eq_right yes,ite_eq_right yes]
  exact ok.conversion.call v recv args

def install (engine : Engine S Q R A) (m : PatternActions.Methods S Q R)
    (slots : Slots A) (fn : ObjectId) : Methods S Q R where
  conversion := { m.conversion with
    callable := fun h v => decide (v = .object fn) || m.conversion.callable h v
    call := invoke engine m slots fn }
  getter := m.getter
  builtin := bySlot engine slots

theorem installed (ok : PatternActions.Models sys m ops) (runs : RunsEngine sys engine run ops) (slots fn) :
    Models sys (install engine m slots fn) (RegExpDynamic.dispatch run ops slots fn) := by
  refine ⟨⟨ok.conversion.get,?_,invoke_iff ok runs slots fn⟩,ok.getter,bySlot_iff runs slots⟩
  intro h v
  dsimp only [install,RegExpDynamic.dispatch]
  rw [ok.conversion.callable]

end JsProof.Flow.PatternProtocol.Dynamic
