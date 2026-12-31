import Test262TemporalFieldCopyCall

/-!
Tie each expected result to a fresh object. Helper arguments are
compared to the fields of its stored payload. Direct ZonedDateTime
checks use ordinary inherited lookup and a branded getter call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)

structure Probe where
  key : Part
  expected : Int
  deriving Lean.ToExpr

def observes (y : Payload) (p : Probe) : Bool :=
  decide (index p.key < 9) && (Literal.integer p.expected).safe &&
    decide (Projection.read y p.key.name = some (.integer p.expected))

inductive Measured (w : World S) (i : ObjectId) : List Probe → Prop where
  | nil : Measured w i []
  | next {p : Probe} {ps} : (Literal.integer p.expected).Exact →
      TemporalAccessor.Obtained (access p.key) ⟨.zonedDateTime,p.key.name⟩ w i (.integer p.expected) →
      Measured w i ps → Measured w i (p::ps)

inductive Expected where
  | helper (fn : Helper) (args : List Literal)
  | numbers (probes : List Probe)
  deriving Lean.ToExpr

def accepts (y : Payload) : Expected → Bool
  | .helper fn vs => TemporalHelpers.check y fn vs
  | .numbers ps => decide (y.family = .zonedDateTime) && !ps.isEmpty && ps.all (observes y)

inductive Passed (w : World S) (j : ObjectId) (y : Payload) : Expected → Prop where
  | helper : TemporalHelpers.Matches y f vs → Passed w j y (.helper f vs)
  | numbers : y.family = .zonedDateTime → (!ps.isEmpty) = true →
      Measured w j ps → Passed w j y (.numbers ps)

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}
variable {ps : List Probe} {expect : Expected}

theorem measured (active : Receiver u j y) (made : w.Created realm.prototype y j u)
    (zoned : y.family = .zonedDateTime) (ok : ps.all (observes y) = true) :
    Measured u j ps := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.all_cons,observes,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨small,exactInt⟩,readout⟩,rest⟩ := ok
    exact .next (Literal.exact_value exactInt)
      (TemporalAccessor.obtained (active.live.fields zoned p.key small) made zoned readout) (ih rest)

theorem passed (active : Receiver u j y) (made : w.Created realm.prototype y j u)
    (ok : accepts y expect = true) : Passed u j y expect := by
  cases expect with
  | helper fn vs => exact .helper (TemporalHelpers.matches_check ok)
  | numbers ps =>
    rw [accepts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .numbers ok.1.1 ok.1.2 (measured active made ok.1.1 ok.2)

structure Task where
  changes : Bag
  form : Form
  store : Option String
  expected : Expected
  deriving Lean.ToExpr

def checkTask (x : Payload) (q : Task) :=
  match change x q.changes with
  | none => false
  | some y => accepts y q.expected

theorem attempt (strict : Bool) (h : Receiver w i x) {q : Task} (ok : checkTask x q = true) :
    ∃ j u y, Called strict i x w q.changes q.form j y u ∧
      Passed u j y q.expected ∧ w.extendsHeap u := by
  unfold checkTask at ok
  cases result : change x q.changes <;> rw [result] at ok
  · cases ok
  obtain ⟨_,_,trace,ext⟩ := call strict q.form h result
  obtain ⟨_,_,_,_,_,_,_,_,made⟩ := trace.inputs
  exact ⟨_,_,_,trace,passed trace.ready made ok,ext⟩

end JsProof.Test262.TemporalFieldCopy
