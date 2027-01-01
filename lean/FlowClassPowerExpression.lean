import FlowRun
import FlowClassPowerMachine

/-! Re-evaluate the whole expression at each name and each reference.
    Calls to a fixed policy keep their source order, including explicit
    Number formatting and implicit conversion to a property key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedPower.PowerFlow
open Values (Number Text Datum)
open Objects (Object Descriptor Key)
open Flow (Runs)
open Flow.OrdinaryAccess
open Flow.Effect (Implements)

def value : Expr → Code Number
  | .square => binary .pow (.ofNat 2) (.ofNat 2)
  | .mixed =>
    (binary .add (.ofNat 1) (.ofNat 2)).bind fun left =>
    (binary .mul (.ofNat 3) (.ofNat 4)).bind fun top =>
    (binary .pow (.ofNat 5) (.ofNat 6)).bind fun bot =>
    (binary .div top bot).bind fun right =>
    binary .sub left right

def key (e : Expr) (explicit : Bool) : Code Key :=
  (value e).bind fun n =>
  (format explicit n).bind fun s =>
  .done (.string s)

theorem known {W Q R A B} {sys : Flow.System W Q R}
    {p : Flow.Plan W Q R A} {s a t} (run : Runs sys p s a t)
    {k : A → Flow.Plan W Q R B} {b u} :
    Runs sys (p.bind k) s b u ↔ Runs sys (k a) t b u := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,next,tail⟩
    obtain ⟨rfl,rfl⟩ := run.deterministic next
    exact tail
  · exact fun tail => ⟨_,_,run,tail⟩

theorem value_run (l ops e h) :
    Runs (machine l ops) (value e) h (e.value ops) h := by
  cases e with
  | square => exact binary_run ..
  | mixed =>
    rw [value,known (binary_run ..),known (binary_run ..),
      known (binary_run ..),known (binary_run ..)]
    exact binary_run ..

theorem key_run (l ops e explicit h) :
    Runs (machine l ops) (key e explicit) h (e.reference ops explicit) h := by
  rw [key,known (value_run ..),known (format_run ..),reference_key]
  exact .done ..

theorem key_name (l ops e h) :
    Runs (machine l ops) (key e false) h (e.key ops) h :=
  key_run l ops e false h

end JsProof.Test262.ComputedPower.PowerFlow
