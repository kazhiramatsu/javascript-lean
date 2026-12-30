import ObjectIntlLanguageIdRun
import ObjectIntlSubclassSetup

/-!
One fresh options reference and a realm-local RangeError prototype.
Read and conversion effects use the separate projections in Obtained.
A malformed tag and a malformed option share the RangeError class,
but the latter necessarily occurs after option retrieval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LanguageId
open Values (Text)
open Options (field)
open Preference (str)
open Subclass (basis Uses uses ctor)
open Temporal.Target (plain)

def initial := ((((basis "toString" false).heap.allocate {}).2).allocate {prototype:=some 0}).2
def world := Subclass.created initial 2
def slots := register (fun _ _ => false) 8 .locale

def complete : Reply → Option (Outcome Unit Value)
  | .returned s =>
    enter slots Service.locale.name (.object 8) [] world fun _ _ h =>
      some (.normal (str s),h)
  | .badTag | .badOption => some (LocaleEntry.range 7 world)

inductive Expected where
  | tag (s : Text)
  | range
  deriving Lean.ToExpr, Repr, DecidableEq

def Expected.accepts (e : Expected) (r : Reply) :=
  match e,r with
  | .tag t,.returned s => decide (s = t)
  | .range,.badTag | .range,.badOption => true
  | _,_ => false

inductive Observed (r : Reply) : Expected → Prop where
  | label : r = .returned s →
      Get plain world 8 (field "toString") (.object 8) 2 (.normal (.object 4),world) →
      complete r = some (.normal (str s),world) → Observed r (.tag s)
  | range : (r = .badTag ∨ r = .badOption) → world.node 9 = none →
      complete r = some (.throwValue (.object 9), (world.allocate {prototype:=some 7}).2) →
      (world.allocate {prototype:=some 7}).2.node 9 = some {prototype:=some 7} →
      Observed r .range

theorem observed {e r} (ok : Expected.accepts e r = true) : Observed r e := by
  cases e <;> cases r <;> try cases ok
  · next t s =>
      have eq : s = t := of_decide_eq_true ok
      subst s
      exact .label rfl ⟨_,.parent (o:={prototype:=some 2}) rfl rfl rfl
        (.own (o:=Subclass.proto "toString" false) rfl (Object.own_put _ _ _)),.data⟩ rfl
  · exact .range (.inl rfl) rfl rfl rfl
  · exact .range (.inr rfl) rfl rfl rfl

structure Trial where
  k : Key
  tag : Text
  x : Input
  expected : Expected
  deriving Lean.ToExpr, Repr, DecidableEq

def Trial.check (c : Codec) (t : Trial) :=
  (run c t.k t.tag t.x).any t.expected.accepts

structure Trial.Proved (c : Codec) (t : Trial) : Prop where
  allocation : Uses .locale initial 3 2 [str t.tag,.object 6]
  options : ∀ ops, LocaleEntry.prepare ops world (.object 6) = some (.normal 6,world)
  result : ∃ r, Executed c t.k t.tag t.x r ∧ Observed r t.expected

theorem Trial.proved {c t} (ok : Trial.check c t = true) : Trial.Proved c t := by
  refine ⟨uses _ _ ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩,fun _ => rfl,?_⟩
  rw [check] at ok
  cases eq : run c t.k t.tag t.x with
  | none => rw [eq] at ok; cases ok
  | some r =>
    rw [eq] at ok
    exact ⟨r,executed eq,observed ok⟩

end JsProof.Objects.Intl.LanguageId
