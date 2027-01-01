import FlowClassRegExpSearch
import FlowClassOrdinarySet

/-! A global or sticky search commits lastIndex before allocating its
    result. Failure to update is a TypeError even when the match failed.
    Preserve effects produced by a setter or a successful resetting write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open OrdinaryAccess (Dispatcher Dispatches)
open RegExpCore (AnswerId)

structure Methods (S Q R : Type) where
  conversion : Coercion.Methods S Q R
  getter : Dispatcher S Q R
  setter : Dispatcher S Q R

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : RegExpUnit.Ops S) : Prop where
  conversion : Coercion.Models sys m.conversion ops.strings.conversion
  getter : Dispatches sys m.getter ops.getter
  setter : Dispatches sys m.setter ops.setter

variable {m : Methods S Q R} {ops : RegExpUnit.Ops S}

def materialize (proto : ObjectId) (s : Text) (n : Nat) :
    RegExpCore.Result → Code S Q R AnswerId
  | none => .done (.normal none)
  | some hit => .read fun h =>
    let (a,t) := h.allocate (RegExpCore.array proto s n hit)
    .write t (.done (.normal (some a)))

theorem materialize_iff (proto s n r) :
    Implements sys (materialize proto s n r)
      (fun h => some (RegExpCore.materialize proto s n r h)) := by
  cases r with
  | none => exact Implements.done _
  | some hit =>
    intro h out t
    rw [materialize,Runs.read_iff]
    dsimp only [RegExpCore.materialize]
    rw [Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem created {proto s n r h out t} (small : n < Arrays.maxLength) :
    Runs sys (materialize proto s n r) h out t ↔ RegExpCore.Materialized proto s n h r (out,t) := by
  rw [materialize_iff,Option.some.injEq,RegExpCore.materialize_iff small]

def write (m : Methods S Q R) (ops : RegExpUnit.Ops S) (i n : Nat) : Code S Q R Bool :=
  OrdinaryAccess.set m.setter i RegExpExec.lastKey (.primitive (.number (.ofNat n))) (.object i)
    ops.fuel

theorem write_iff (ok : Models sys m ops) (i n) :
    Implements sys (write m ops i n) (RegExpCore.write ops i n) :=
  OrdinaryAccess.set_iff ok.setter i _ _ _ _

def commit (m : Methods S Q R) (ops : RegExpUnit.Ops S) (p : RegExpCore.Code)
    (s : Text) (i : ObjectId) (r : RegExpCore.Result) : Code S Q R AnswerId :=
  let result := materialize ops.arrayPrototype s p.captures r
  if p.stateful then next (write m ops i (RegExpCore.last r)) fun allowed =>
    if allowed then result else .done .typeError
  else result

theorem commit_iff (ok : Models sys m ops) (p s i r) :
    Implements sys (commit m ops p s i r) (RegExpCore.commit ops p s i r) := by
  intro h out t
  dsimp only [commit,RegExpCore.commit]
  cases p.stateful
  · exact materialize_iff ..
  · refine chain (write_iff ok i (RegExpCore.last r))
      (k := fun b => if b then materialize ops.arrayPrototype s p.captures r else .done .typeError)
      (g := fun b u => some (if b then RegExpCore.materialize ops.arrayPrototype s p.captures r u
        else (.typeError,u))) ?_
    intro b
    cases b
    · exact Implements.done _
    · exact materialize_iff ..

theorem committed (ok : Models sys m ops) {p : RegExpCore.Code} {s i r h out t}
    (small : p.captures < Arrays.maxLength) :
    Runs sys (commit m ops p s i r) h out t ↔ RegExpCore.Committed ops p s i r h (out,t) :=
  (commit_iff ok p s i r).trans (RegExpCore.commit_iff small)

theorem denied (ok : Models sys m ops) {p : RegExpCore.Code} {s i r h t}
    (stateful : p.stateful = true) (small : p.captures < Arrays.maxLength)
    (failed : Runs sys (write m ops i (RegExpCore.last r)) h (.normal false) t) :
    Runs sys (commit m ops p s i r) h .typeError t :=
  (committed ok small).mpr
    (RegExpCore.readonly stateful (Objects.set_iff.mpr ((write_iff ok ..).mp failed)) s)

end JsProof.Flow.PatternActions
