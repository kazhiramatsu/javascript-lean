import Test262TemporalStringSeriesCall

/-!
A single immutable input or one mutable string binding supplies the
successive argument values. The accessor and constructor allocations
from earlier calls are retained.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
variable {S : Type} {s : Signature} {z : Bool} {r : Realm}
  {p : Program} {a : Anchor} {q : Probe} {as : List Anchor} {x : Text} {b c : Point}
  {i j k : ObjectId} {strict : Bool} {host : Host}
open TemporalZone (Zones store)
open TemporalRound (Held Created)
open TemporalInvalid (Ready Caught)
open TemporalTransfer (Bound bound)
variable {m n l : Memory S}
variable {ids : Names}
open TemporalInvalid (text)
open TemporalPrecision (Bag Seen)
open Objects.Temporal.Options (Field)

abbrev value (x : Text) := text x

def Updates (strict : Bool) (x : Text) (xs : List Text) (e : TopLevel.Env) : Prop :=
  e.read (.script strict) (key "str") = some (value x) ∧
  match xs with
  | [] => True
  | y :: ys => ∃ next, e.assign (.script strict) (key "str") (value y) = some next ∧
      next.target = e.target ∧ Updates strict y ys next

theorem updates (strict : Bool) (x : Text) (xs : List Text) (e : TopLevel.Env) :
    Updates strict x xs (e.push (key "str") ⟨some (value x),true⟩) := by
  induction xs generalizing e x with
  | nil =>
    rw [Updates]
    exact ⟨TopLevel.read_head _ _ _ _,trivial⟩
  | cons y ys ih =>
    rw [Updates]
    exact ⟨TopLevel.read_head _ _ _ _,_,TopLevel.assign_head _ _ _ _ _,rfl,ih _ _⟩

def Variable (strict : Bool) (x : Text) (xs : List Text) : Prop :=
  ∀ global, ∃ (initial ready : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) (key "str") .mutable = some initial ∧
    initial.read (.script strict) (key "str") = none ∧
    initial.initialize (key "str") (value x) = some ready ∧ ready.target = global ∧
    Updates strict x xs ready

theorem mutable_string (strict : Bool) (x : Text) (xs : List Text) : Variable strict x xs := by
  intro global
  let e := (TopLevel.Env.mk global []).push (key "str") TopLevel.Kind.mutable.initial
  exact ⟨e,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,rfl,updates _ _ _ _⟩

def Sources (strict : Bool) : List Row → Prop
  | [] => True
  | [a] => Bound strict "str" (value a.arg)
  | a::b::xs => Variable strict a.arg (b.arg :: xs.map Row.arg)

theorem sources (strict : Bool) (rows : List Row) : Sources strict rows := by
  rcases rows with _|⟨a,_|⟨b,xs⟩⟩
  · trivial
  · exact bound _ _ _
  · exact mutable_string _ _ _

def Row.valid (s : Signature) (as : List Anchor) (row : Row) :=
  !row.probes.isEmpty && row.probes.all (permitted s as row.arg)

inductive Rows (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) : List Row → Memory S → Memory S → Prop
  | nil {m : Memory S} : Rows strict host s as ids [] m m
  | cons {row : Row} {rows : List Row} {m l n : Memory S} :
      Probed strict host s as ids row.arg row.probes m l →
      Rows strict host s as ids rows l n → Rows strict host s as ids (row::rows) m n

theorem rows {rs : List Row} (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : rs.all (Row.valid s as) = true) :
    ∃ n, Rows strict host s as ids rs m n ∧ Ext m n := by
  induction rs generalizing m with
  | nil => exact ⟨m,.nil,Ext.refl _⟩
  | cons row rest ih =>
    rw [List.all_cons,Bool.and_eq_true,Row.valid,Bool.and_eq_true] at ok
    obtain ⟨l,first,ml⟩ := probes strict h env ok.1.2
    obtain ⟨n,tail,ln⟩ := ih (h.more ml.heap) (env.more ml) ok.2
    exact ⟨n,.cons first tail,ml.next ln⟩

end JsProof.Test262.TemporalStringSeries
