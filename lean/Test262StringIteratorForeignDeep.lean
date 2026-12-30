import Test262StringIteratorForeignRealm
import ObjectForInExact

/-! The deepEqual.js structural branch for two fresh ordinary records.
Each has exactly two enumerable string properties, no inherited
enumerable names, no iterable method and no tag override. Sorting the
same two key lists yields identical traversal order in both realms. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringIteratorForeign
open Objects
open Objects.Strings.Iteration
open StringIteration (initial Frame install start observed)
open StringScripts (World getter)
open Values (Text Datum)
open IteratorResult (valueKey doneKey)
open IteratorObjects (tagKey iteratorKey)

def names := [Assignments.ascii "value", Assignments.ascii "done"]

def Keys (h : World) (i : ObjectId) : Prop :=
  ForIn.Walk ForIn.still h (ForIn.start i) names h ∧
  names.Nodup ∧ ∀ name, name ∈ names ↔
    ∃ n owner d, Search h i (.string name) n (some ⟨owner,d⟩) ∧ d.enumerable = true

theorem enumerated (hit : ForIn.run ForIn.still 12 h (ForIn.start i) = some (names,h)) :
    Keys h i := ⟨ForIn.sound hit,(ForIn.enumeration hit).2⟩

def record (h : World) (d : Datum) (b : Bool) :=
  IteratorResult.create h 0 (.primitive d) b

structure Record (before : World) (out : ObjectId × World) (d : Datum) (b : Bool) : Prop where
  made : IteratorResult.Created before 0 (.primitive d) b out.1 out.2
  keys : Keys out.2 out.1
  tag : Get getter out.2 out.1 tagKey (.object out.1) 2 (.normal .undef,out.2)
  iterator : Get getter out.2 out.1 iteratorKey (.object out.1) 2 (.normal .undef,out.2)
  done : Get getter out.2 out.1 doneKey (.object out.1) 1 (.normal (.primitive (.flag b)),out.2)
  value : Get getter out.2 out.1 valueKey (.object out.1) 1 (.normal (.primitive d),out.2)

theorem plain {h : World} {d : Datum} {b : Bool}
    (keys : ForIn.run ForIn.still 12 (record h d b).2 (ForIn.start (record h d b).1) =
      some (names,(record h d b).2))
    (tag : Objects.get getter (record h d b).2 (record h d b).1 tagKey
      (.object (record h d b).1) 2 = some (.normal .undef,(record h d b).2))
    (iter : Objects.get getter (record h d b).2 (record h d b).1 iteratorKey
      (.object (record h d b).1) 2 = some (.normal .undef,(record h d b).2)) :
    Record h (record h d b) d b :=
  let made := IteratorResult.created h 0 (.primitive d) b
  ⟨made,enumerated keys,get_iff.mpr tag,get_iff.mpr iter,
    (made.reads getter).2,(made.reads getter).1⟩

-- A nonempty string yields its result record from the suspended
-- generator context. Its caller creates the expected ObjectLiteral
-- in a different realm. Only primitive fields cross the comparison.
def Deep (s t u : Text) (r : Reply) (d : Datum) (b : Bool) : Prop :=
  ∃ actual expected,
    Record (start u).heap actual (observed r) r.value.isNone ∧
    Record (later s t).heap expected d b ∧
    Ref.mk .guest actual.1 ≠ Ref.mk .home expected.1 ∧
    observed r = d ∧ r.value.isNone = b

theorem compared (s t u : Text) (r : Reply)
    (value : Harness.same (observed r) d = true)
    (flag : Harness.same (.flag r.value.isNone) (.flag b) = true) : Deep s t u r d b :=
  ⟨record (start u).heap _ _,record (later s t).heap _ _,
   plain rfl rfl rfl,plain rfl rfl rfl,Ne.symm (separated _ _),
   (Harness.same_iff _ _).mp value,Datum.flag.inj ((Harness.same_iff _ _).mp flag)⟩

end JsProof.Test262.StringIteratorForeign
