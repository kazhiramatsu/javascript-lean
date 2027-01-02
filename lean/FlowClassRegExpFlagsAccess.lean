import FlowClassRegExpFlagsWalk

/-! An abrupt prefix fixes the result on every extension. Lookup of
    flags first distinguishes a builtin accessor from a shadowing
    property and passes the original receiver to either branch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.FlagSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open RegExpFlags (Flag prepend order)
open RegExpFlags.Through (Reader)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open RegExpFlags.Through (Visited)
variable {fire : Dispatcher S Q R} {call : Calls S}

theorem halted {read : Reader S} {i xs h out}
    (hit : Visited read i xs h out) (failed : ∀ d, out.1 ≠ .normal d) (tail : List Flag) :
    Visited read i (xs ++ tail) h out := by
  induction hit with
  | done => exact False.elim (failed _ rfl)
  | error caught => exact .error caught
  | thrown caught => exact .thrown caught
  | next first _ ih =>
    refine .next first (ih ?_)
    intro d eq
    apply failed (prepend _ _ d)
    rw [Outcome.map,eq]
    rfl

theorem stopped {get : Getter S Q R} {read : Reader S} {i xs h out t}
    (ok : Models sys get read) (hit : Runs sys (walk get i xs) h out t)
    (failed : ∀ d, out ≠ .normal d) (tail : List Flag) :
    Runs sys (walk get i (xs ++ tail)) h out t :=
  (visited ok).mpr (halted ((visited ok).mp hit) failed tail)

def run (fire : Dispatcher S Q R) (fuel : Nat) : Objects.Value → Code S Q R Objects.Value
  | .object i => Coercion.transform (walk (ordinary fire fuel) i order)
      (Outcome.map (fun s => Objects.Value.primitive (.text s)))
  | _ => .done .typeError

theorem run_iff (ok : Dispatches sys fire call) (fuel v) :
    Implements sys (run fire fuel v) (fun h => RegExpFlags.run call fuel h v) := by
  cases v with
  | object i =>
    exact ObjectEffect.map (collect_iff ok i fuel order)
      (Outcome.map (fun s => Objects.Value.primitive (.text s)))
  | _ => exact Implements.done _

def access (fire : Dispatcher S Q R) (id fuel i : Nat) (k : Key) : Code S Q R Objects.Value :=
  (OrdinaryAccess.lookup i k fuel).bind fun hit =>
    let d := hit.map Found.descriptor
    if RegExpFlags.builtin id d then run fire fuel (.object i)
    else OrdinaryAccess.read fire (.object i) d

theorem access_iff (ok : Dispatches sys fire call) (id fuel i k) :
    Implements sys (access fire id fuel i k) (fun h => RegExpFlags.access call id fuel h i k) := by
  refine OrdinaryAccess.after_lookup
    (k := fun d => if RegExpFlags.builtin id d then run fire fuel (.object i)
      else OrdinaryAccess.read fire (.object i) d)
    (f := fun d h => if RegExpFlags.builtin id d then RegExpFlags.run call fuel h (.object i)
      else some (readDescriptor call h (.object i) d)) i k fuel ?_
  intro d h out t
  dsimp only
  cases RegExpFlags.builtin id d
  · exact OrdinaryAccess.read_iff ok _ d
  exact run_iff ok fuel (.object i)

end JsProof.Flow.FlagSchedule
