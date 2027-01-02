import FlowClassRegExpUnitScan

/-! A sticky or global match writes the new cursor first.
    A miss writes zero. A denied write cannot expose a result array. -/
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

def materialize (proto : ObjectId) (s : Text) : Position → Code S Q R Answer
  | none => .done (.normal none)
  | some (i,u) => .read fun h =>
    let (a,t) := h.allocate (RegExpUnit.array proto s i u)
    .write t (.done (.normal (some a)))

theorem materialize_iff (proto s pos) :
    Implements sys (materialize proto s pos)
      (fun h => some (RegExpUnit.materialize proto s pos h)) := by
  cases pos with
  | none => exact Implements.done _
  | some hit =>
    obtain ⟨i,u⟩ := hit
    intro h out t
    rw [materialize,Runs.read_iff]
    dsimp only [RegExpUnit.materialize]
    rw [Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem created {proto s pos h out t} :
    Runs sys (materialize proto s pos) h out t ↔ RegExpUnit.Materialized proto s h pos (out,t) := by
  rw [materialize_iff,Option.some.injEq,RegExpUnit.materialize_iff]

def commit (m : Methods S Q R) (ops : Ops S) (p : RegExpUnit.Code)
    (s : Text) (i : ObjectId) (pos : Position) : Code S Q R Answer :=
  let result := materialize ops.arrayPrototype s pos
  if p.stateful then next (PatternActions.write m ops i (RegExpUnit.last pos)) fun yes =>
    if yes then result else .done .typeError
  else result

theorem commit_iff (ok : Models sys m ops) (p s i pos) :
    Implements sys (commit m ops p s i pos) (RegExpUnit.update ops p s i pos) := by
  intro h out t
  dsimp only [commit,RegExpUnit.update]
  cases p.stateful
  · exact materialize_iff ..
  refine chain (PatternActions.write_iff ok i (RegExpUnit.last pos))
    (k := fun b => if b then materialize ops.arrayPrototype s pos else .done .typeError)
    (g := fun b u => some (if b then RegExpUnit.materialize ops.arrayPrototype s pos u
      else (.typeError,u))) ?_
  intro b
  cases b
  · exact Implements.done _
  · exact materialize_iff ..

theorem denied {p : RegExpUnit.Code} {s i pos h t}
    (active : p.stateful = true)
    (failure : Runs sys (PatternActions.write m ops i (RegExpUnit.last pos)) h (.normal false) t) :
    Runs sys (commit m ops p s i pos) h .typeError t := by
  dsimp only [commit]
  rw [ite_eq_left active]
  exact .bind failure .done

end JsProof.Flow.SingleUnit
