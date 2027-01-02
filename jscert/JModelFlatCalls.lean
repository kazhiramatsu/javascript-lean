import JModelArraySource
import Test262ArrayFlat

/-!
Calls, assignment and both operands of a comparison run left to right.
An assertion handling an exception can continue only in the state in
which the operation threw. No normal completion satisfies that test.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.FlatCalls
open Test262 ArraySegment
open Test262.ArrayFlat
open IteratorCells (Memory)
variable {a s : Bool} {h t z : Memory}

def comparePair (elements a s : Bool) (x y : ArrayFlat.Expr) : Part Memory :=
  deliver (fun u => x.eval a s u) (fun u v w => x.Evaluated a s u v w)
    (fun ok => evaluated ok) fun v =>
  deliver (fun u => y.eval a s u) (fun u v w => y.Evaluated a s u v w)
    (fun ok => evaluated ok) fun w =>
  gate (fun u => if elements then ArrayFlat.compare u v w else decide (v = w))
    (fun u => if elements then EqualElements u v w else v = w) (by
      intro u ok
      cases elements with
      | true => exact compared ok
      | false => exact of_decide_eq_true (p := v = w) ok) skip

theorem compared_iff {e x y} :
    (comparePair e a s x y).seen h z ↔ Tested e a s h x y z := by
  constructor
  · rintro ⟨v,u,left,w,_,right,same,rfl⟩; exact ⟨v,u,w,left,right,same⟩
  · rintro ⟨v,u,w,left,right,same⟩; exact ⟨v,u,left,w,z,right,same,rfl⟩

def command (a s : Bool) : ArrayFlat.Step → Part Memory
  | .write fresh name x =>
    deliver (fun u => x.eval a s u) (fun u v w => x.Evaluated a s u v w)
      (fun ok => evaluated ok) fun v =>
    update (fun u => writeVar u fresh name v) (fun u => IsWrite u fresh name v)
      (fun ok => written ok)
  | .discard c =>
    update (fun u => ArrayFlat.Step.advance a s u (.discard c))
      (fun u v => ∃ x, c.Ran a s u (.normal x,v))
      (fun ok => ArrayFlat.step (x := .discard c) ok)
  | .throws tag c =>
    deliver (fun u => c.run a s u) (fun u r v => c.Ran a s u (r,v))
      (fun ok => call_iff.mp ok) fun r =>
    gate (fun t => agrees tag t r) (fun t => Agrees tag t r) (fun ok => caught ok) skip
  | .method m want => gate (fun u => checkMethod u m want)
      (fun u => HasMethod u m want) (fun ok => available ok) skip
  | .same x y => comparePair false a s x y
  | .compare x y => comparePair true a s x y

theorem command_iff {x : ArrayFlat.Step} :
    (command a s x).seen h z ↔ x.Done a s h z := by
  cases x with
  | write | discard => rfl
  | same | compare => exact compared_iff
  | method => exact and_comm
  | throws =>
    constructor
    · rintro ⟨r,_,hit,ok,rfl⟩; exact ⟨r,hit,ok⟩
    · rintro ⟨r,hit,ok⟩; exact ⟨r,z,hit,ok,rfl⟩

theorem command_run {x : ArrayFlat.Step} :
    (command a s x).run h = x.advance a s h := by
  cases x <;> rfl

theorem observations {xs} :
    (series (command a s) xs).seen h z ↔ Executes a s h xs z := by
  induction xs generalizing h with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro ok; cases ok; exact rfl
  | cons x xs ih =>
    constructor
    · rintro ⟨u,head,tail⟩; exact .cons (command_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | cons head tail => exact ⟨_,command_iff.mpr head,ih.mpr tail⟩

theorem execution {xs} : (series (command a s) xs).run h = execute a s h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    change ((command a s x).run h >>= (series (command a s) xs).run) = _
    rw [command_run,execute]
    cases x.advance a s h with
    | none => rfl
    | some _ => exact ih

theorem trace {xs} : Trace (series (command a s) xs) h z ↔ execute a s h xs = some z := by
  rw [trace_iff,execution]

theorem caught_between {xs ys tag c}
    (tr : Trace (series (command a s) (xs ++ .throws tag c :: ys)) h z) :
    ∃ u v r, Trace (series (command a s) xs) h u ∧ c.Ran a s u (r,v) ∧
      Agrees tag v r ∧ (∀ w, r ≠ .normal w) ∧ Trace (series (command a s) ys) v z := by
  obtain ⟨u,left,rest⟩ := trace_split.mp tr
  obtain ⟨v,hit,right⟩ := continue_iff.mp rest
  obtain ⟨r,ran,ok⟩ := command_iff.mp hit.retains
  refine ⟨u,v,r,left,ran,ok,?_,right⟩
  intro w eq
  cases eq
  exact ok

def program (f : Flavor) (p : ArrayFlat.Program) :=
  series (command p.argumentsAlias f.permit) p.steps

theorem replay {f} (p : ArrayFlat.Program) (ok : verify f p = true) :
    Replay (some initial) (program f p) := by
  have yes : (execute p.argumentsAlias f.permit initial p.steps).isSome = true :=
    (Bool.and_eq_true_iff.mp ok).2
  cases hit : execute p.argumentsAlias f.permit initial p.steps with
  | none => rw [hit] at yes; cases yes
  | some z =>
    have tr := trace.mpr hit
    exact ⟨_,_,rfl,tr,tr.retains⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {f : Flavor}
    {mode : Bool} {src : String} :
    Pass f mode src ↔ (f = .strict → mode = true) ∧
      Accepted sys w lexAll parse mode src (fun p =>
        p.admissible f = true ∧ ∃ z, (program f p).seen initial z) := by
  rw [accepted_iff]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => observations.symm

end JsProof.JSCert.Registered.FlatCalls
