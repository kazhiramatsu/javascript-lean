import FlowClassHomeCast

/-! Addition chooses the default hint. The concat method is retrieved before coercion and requests the string hint. A thrown value bypasses concatenation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

def finish (left : Text) : Output → Code Output
  | .normal (.primitive (.text right)) =>
    if left.length + right.length ≤ 9007199254740991 then
      .done (.normal (.primitive (.text (left ++ right))))
    else .blocked "result text too long"
  | .normal _ => .blocked "expected string"
  | other => .done other

theorem finish_effect (s out h) : effect (finish s out) h = StringHome.append s (out,h) := by
  rcases out with ((_|_|_|_|_|right)|_|_)|_|_ <;> try rfl
  simp only [finish,StringHome.append]
  split <;> rfl

def concatLookup : Operator → Code Unit
  | .add => .done ()
  | .concatenate => getId (proto .current) "concat" (concat .current)

theorem concat_effect (r op x) :
    effect (concatLookup op) (Operand.heap r op x) = some ((),x.heap r op) := by
  cases op with
  | add => rfl
  | concatenate =>
    cases x with
    | real s => exact read_effect (concat_read (wrapper s) (some s))
    | copied => exact read_effect (concat_read (replacement .concatenate r) none)

def combinePlan (r : Ref) (op : Operator) (s : Text) (x : Operand) : Code Output :=
  (concatLookup op).bind fun _ =>
  if x.valid then (cast r op x).bind (finish s)
  else .blocked "invalid string argument"

theorem combine_effect (r op s x) :
    effect (combinePlan r op s x) (x.heap r op) = combine r op s x := by
  rw [combinePlan,sequence,concat_effect,combine]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases x.valid with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,sequence,cast_effect]
    rcases convert r op x with _|⟨out,u⟩
    · rfl
    exact finish_effect s out u

end JsProof.Test262.StringMethod.HomeFlow
