import Test262TemporalAPI
import Test262Assert

/-!
Every ordinary method and constructor has a callable value. The optional
first assertion reads the same site that the helper will later modify.
Only the path and property key can select the intrinsic signature.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TemporalMetadata
open Values Properties

def family : List String → String → Table
  | ["Temporal"], _ => TemporalAPI.constructors
  | ["Temporal",x], key =>
    if key = "name" ∨ key = "length" then TemporalAPI.constructors else TemporalAPI.methods x
  | "Temporal" :: x :: _ :: _, _ => TemporalAPI.methods x
  | _, _ => []

def table (s : Statement) := family s.target s.property

theorem stable {a b : Statement} (receiver : a.target = b.target)
    (key : a.property = b.property) :
    Properties.lookup (table a) a = Properties.lookup (table b) b := by
  unfold table
  rw [receiver,key]
  exact lookup_path_only _ receiver key

inductive Expected where
  | text (units : Text)
  | number (n : Nat)
  deriving Lean.ToExpr

def Expected.datum : Expected → Datum
  | .text t => .text t
  | .number n => .number (Number.ofNat n)

structure Read where
  path : List String
  typeOf : Bool
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  initial : Option Read
  descriptor : Statement
  deriving Lean.ToExpr

-- Observing typeof on the method slot does not depend on the callable's
-- object identity. Reading name or length returns the actual own value.
def result (site : Site) (typeOf : Bool) (fn : Objects.ObjectId) : Option Datum :=
  match typeOf,site.original fn with
  | true,.object _ => some (.text ((bytes "function").map Char.toNat))
  | false,.primitive v => some v
  | _,_ => none

theorem independent (site : Site) (typeOf : Bool) (fn : Objects.ObjectId) :
    result site typeOf fn = result site typeOf 0 := by
  obtain ⟨m,f⟩ := site
  cases f <;> cases typeOf <;> rfl

def before (s : Statement) (p : Site) : Option Read → Bool
  | none => true
  | some r =>
    decide (r.path = s.target ++ [s.property]) &&
      (result p r.typeOf 0).any (fun v => Harness.accepts (some true) v r.expected.datum)

def Observed (s : Statement) (p : Site) : Option Read → Prop
  | none => True
  | some r =>
    r.path = s.target ++ [s.property] ∧
    ∀ fn, ∃ value, result p r.typeOf fn = some value ∧
      Harness.Returns (some true) value r.expected.datum

theorem observed {s : Statement} {p : Site} {r : Option Read}
    (ok : before s p r = true) : Observed s p r := by
  cases r with
  | none => exact True.intro
  | some r =>
    rw [before,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1,fun fn => ?_⟩
    have ok := ok.2
    cases out : result p r.typeOf 0 with
    | none => rw [out] at ok; cases ok
    | some value =>
      rw [out] at ok
      exact ⟨value,(independent _ _ _).trans out,(Harness.accepts_iff _ _ _).mp ok⟩

def checkFor (table : Statement → Table) (program : Program) : Bool :=
  let s := program.descriptor
  s.check (table s) && (Properties.lookup (table s) s).any (fun p => before s p program.initial)

def VerifiedFor (table : Statement → Table) (program : Program) : Prop :=
  let s := program.descriptor
  ∃ p, Properties.lookup (table s) s = some p ∧ p.entry ∈ table s ∧
    p.entry.locate s = some p.field ∧ Observed s p program.initial ∧
    Matches s p ∧ Executes s p

theorem verifiedFor (table : Statement → Table) {program : Program}
    (ok : checkFor table program = true) : VerifiedFor table program := by
  unfold checkFor at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨p,hit,member,slot,_,_,attrs,run⟩ := (Statement.check_iff _ _).mp ok.1
  have init := ok.2
  rw [hit] at init
  exact ⟨p,hit,member,slot,observed init,attrs,run⟩

def check := checkFor table
def Verified := VerifiedFor table

theorem verified {program : Program} (ok : check program = true) : Verified program :=
  verifiedFor table ok

end JsProof.Test262.TemporalMetadata
