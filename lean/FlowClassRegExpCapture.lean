import FlowClassRegExpProtocol
import ObjectRegExpRender

/-! Read each numbered capture on the heap left by its predecessor. Preserve undefined and distinguish it from the string produced by conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}

theorem proceed {A B : Type} {first : Code S Q R A} {k : A → Code S Q R B}
    {f : ObjectEffect.Operation S A} {g : A → ObjectEffect.Operation S B}
    (a : Implements sys first f) (b : ∀ x, Implements sys (k x) (g x)) :
    Implements sys (next first k) (fun h => Outcome.after (f h) g) :=
  ObjectEffect.chain a b

def get (m : Methods S Q R) (ops : RegExpExec.Ops S) (i : ObjectId) (k : Key) :=
  OrdinaryAccess.get m.getter i k (.object i) ops.fuel

theorem get_iff (ok : Models sys m ops) (i k) :
    Implements sys (get m ops i k) (fun h => RegExpExec.get ops h i k) :=
  OrdinaryAccess.get_iff ok.getter i k (.object i) ops.fuel

def asCapture (m : Methods S Q R) (ops : RegExpExec.Ops S) (v : Objects.Value) :
    Code S Q R Capture :=
  if v = .undef then .done (.normal none)
  else next (PatternActions.text m.conversion ops.strings v) fun s => .done (.normal (some s))

theorem asCapture_iff (ok : Models sys m ops) (v) :
    Implements sys (asCapture m ops v) (RegExpReplace.convert ops v) := by
  intro h a t
  rw [asCapture,RegExpReplace.convert]
  by_cases empty : v = .undef
  · rw [ite_eq_left empty,ite_eq_left empty]
    exact Implements.done _
  rw [ite_eq_right empty,ite_eq_right empty]
  exact proceed (g := fun s h => some (Objects.Completion.normal (some s),h))
    (PatternActions.text_iff (ops := ops.strings) ok.conversion v)
    (fun _ => Implements.done _)

def capture (m : Methods S Q R) (ops : RegExpExec.Ops S) (i n : Nat) :=
  next (get m ops i (Assign.indexKey n)) (asCapture m ops)

theorem capture_iff (ok : Models sys m ops) (i n) :
    Implements sys (capture m ops i n) (fun h => RegExpReplace.capture ops h i n) :=
  proceed (get_iff ok i _) (asCapture_iff ok)

def collect (m : Methods S Q R) (ops : RegExpExec.Ops S) (i : ObjectId) :
    Nat → Nat → Code S Q R Captures
  | 0,_ => .done (.normal [])
  | n+1,k => next (capture m ops i k) fun a =>
      next (collect m ops i n (k+1)) fun xs => .done (.normal (a :: xs))

theorem collect_iff (ok : Models sys m ops) (i n k) :
    Implements sys (collect m ops i n k) (RegExpReplace.gatherCaptures ops i n k) := by
  induction n generalizing k with
  | zero => exact Implements.done _
  | succ n ih =>
    rw [collect]
    refine proceed (g := fun a u => Outcome.after (RegExpReplace.gatherCaptures ops i n (k+1) u)
      fun xs t => some (Objects.Completion.normal (a :: xs),t)) (capture_iff ok i k) ?_
    exact fun a => proceed (g := fun xs t => some (Objects.Completion.normal (a :: xs),t))
      (ih (k+1)) (fun _ => Implements.done _)

end JsProof.Flow.ReplacementSchedule
