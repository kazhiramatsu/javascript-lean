import ObjectIntlCivilEraParts

/-!
Each labelled group checks the shape of its own assertion after
finishing the per-year loop. Separate label spelling from era identity.
A distinguishing display preserves the result even on translations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CivilEra
open Temporal.Civil (System)
open Values (Text)
open Options (ascii)
open NumberSpan (Item textValue render)
open TemporalWall (heap part)
open LunarFields (find owns)

inductive Criterion where
  | unique | bridge | constant
  deriving Repr, Lean.ToExpr, DecidableEq

structure Group where
  system : System
  years : List Year
  deriving Repr, Lean.ToExpr, DecidableEq

def keys (s : System) : List Year → Option (List Text)
  | [] => some []
  | y::ys => do
    let tag ← code s y
    return ascii tag :: (← keys s ys)

inductive Years (s : System) (label : Text → Text) :
    List Year → List Text → Prop
  | nil : Years s label [] []
  | next : Initializes y → code s y = some tag →
      (∀ a gap, Assertions a gap (label (ascii tag))) →
      Years s label ys out → Years s label (y::ys) (label (ascii tag)::out)

theorem visit {s ys tags} (read : keys s ys = some tags)
    (f : Text → Text) (present : ∀ t ∈ tags, f t ≠ []) :
    Years s f ys (tags.map f) := by
  induction ys generalizing tags with
  | nil => cases read;exact .nil
  | cons y ys ih =>
    rw [keys] at read
    obtain ⟨tag,value,read⟩ := Assign.bind_some_iff.mp read
    obtain ⟨tail,more,read⟩ := Assign.bind_some_iff.mp read
    cases read
    refine .next (initialized _) value (fun _ _ => assertions _ _ _ (present _ (.head _))) ?_
    exact ih more (fun t hit => present t (.tail _ hit))

def test : Criterion → List Text → Bool
  | .unique,ts => decide ((collect [] ts).length = ts.length)
  | .bridge,[x,y,z] => decide (x = y ∧ x ≠ z)
  | .constant,[x,y] => decide (x = y)
  | _,_ => false

def Observes : Criterion → List Text → Prop
  | .unique,ts => ∀ id reg, Construct id reg [] ts ts.length
  | .bridge,[x,y,z] => x = y ∧ x ≠ z
  | .constant,[x,y] => x = y
  | _,_ => False

theorem observes {rule ts} (yes : test rule ts = true) {f} (d : Distinct f) :
    Observes rule (ts.map f) := by
  cases rule with
  | unique =>
    rw [test,decide_eq_true_eq] at yes
    intro id reg
    have ok := cardinality d id reg ts
    rw [List.length_map,← yes]
    exact ok
  | bridge =>
    obtain _|⟨x,_|⟨y,_|⟨z,_|rest⟩⟩⟩ := ts <;> try cases yes
    rw [test,decide_eq_true_eq] at yes
    exact ⟨congrArg _ yes.1, fun h => yes.2 (d.injective _ _ h)⟩
  | constant =>
    obtain _|⟨x,_|⟨y,_|rest⟩⟩ := ts <;> try cases yes
    rw [test,decide_eq_true_eq] at yes
    exact congrArg _ yes

def check (rule : Criterion) (g : Group) :=
  match keys g.system g.years with
  | some ts => test rule ts
  | none => false

def Holds (rule : Criterion) (g : Group) :=
  DateAccess.Visited (calendar g.system) ∧ ∀ f, Distinct f →
    ∃ result, Years g.system f g.years result ∧ Observes rule result

theorem holds {rule g} (ok : check rule g = true) : Holds rule g := by
  refine ⟨DateAccess.visited _,fun f d => ?_⟩
  cases e : keys g.system g.years with
  | none => rw [check,e] at ok;cases ok
  | some tags =>
    have yes : test rule tags = true := by rw [check,e] at ok;exact ok
    exact ⟨_,visit e f (fun t _ => d.visible t),observes yes d⟩

end JsProof.Objects.Intl.CivilEra
