import ObjectIntlCollatorRequested
import ObjectArraySearchProbe

/-!
The discovery loop uses a fresh object and the computed property
assignment, then appends one result per distinct non-undefined field.
The conflicting keyword is the last value with a different strict
comparison, including the string "false" in the caseFirst iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorRequested
open Values (Text)
open Options (ascii field)
open Options.Record (ordinary)
open CollatorKeys
open Numeral (Catalog stage revise)

inductive Field where
  | numeric | casing
  deriving Repr, Lean.ToExpr, DecidableEq

def Field.axis : Field → Axis
  | .numeric => .kn
  | .casing => .kf

def Field.options : Field → List Literal
  | .numeric => [.flag true,.flag false]
  | .casing => [.string (ascii "upper"),.string (ascii "lower"),.string (ascii "false")]

def fresh (o : Object) : Heap Unit := ⟨[{},o],()⟩

theorem setOption (t : Trial) (ops : Calls Unit) :
    Set ops (fresh ordinary) 1 (field t.axis.name) t.option.value (.object 1) 2
      (.normal true, fresh t.options) := by
  have here : (fresh ordinary).node 1 = some ordinary := rfl
  have proto : (fresh ordinary).node 0 = some {} := rfl
  exact ⟨none,.parent here rfl rfl (.missing proto rfl rfl),
    .absent (.create here rfl rfl)⟩

def equal (x y : Literal) := ArraySearch.equal .indexOf x.value y.value

def push (xs : List Literal) (v : Literal) : List Literal :=
  if ArraySearch.equal .indexOf v.value .undef || xs.any (equal v)
  then xs else xs ++ [v]

def other (f : Field) (x : Literal) : Option Literal :=
  f.options.foldl (fun r y => if equal y x then r else some y) none

theorem discovers (f : Field) : f.options.foldl push [] = f.options := by
  cases f <;> rfl

def extension (b : Base) (f : Field) (x : Literal) :=
  b.tag ++ (ascii ("-u-" ++ f.axis.tag ++ "-") ++ x.option)

def language (b : Base) (f : Field) (x : Literal) :=
  appended b [ascii "u",ascii f.axis.tag,x.option]

def ready (b : Base) (f : Field) (v : Literal) :=
  v.accepted f.axis &&
    decide (present f.axis v.option = v) &&
    decide (Language.parts (extension b f v) = language b f v) &&
    match other f v with
    | none => false
    | some y => f.options.any (fun x => decide (x = y)) && decide (v.option ≠ y.option)

theorem allReady (b : Base) (f : Field) : f.options.all (ready b f) = true := by
  cases f <;> cases b <;> rfl

theorem wins {row : Catalog} {x} (ok : row.supports x = true) :
    pick row none (some x) = ⟨x,false⟩ := by
  rw [pick,stage,revise]
  change (if x ≠ row.defaultSystem ∧ row.supports x = true then _ else _) = _
  by_cases same : x = row.defaultSystem
  · rw [ite_eq_right (fun h => h.1 same),same]
  · rw [ite_eq_left ⟨same,ok⟩]

structure Available (d : Data) (b : Base) (f : Field) : Prop where
  best : d.best b.tag = b.tag
  has : ∀ x ∈ f.options, (d.rows .sort b.tag f.axis).supports x.option = true

theorem possible (b : Base) (f : Field) : Available sample b f := by
  refine ⟨rfl,?_⟩
  have qs : f.options.all (fun x =>
      (sample.rows .sort b.tag f.axis).supports x.option) = true := by cases f <;> rfl
  exact (Values.checked_all _ _).mp qs

private theorem presentOption {y : Literal} (xs : List Literal)
    (ok : xs.any (fun x => decide (x = y)) = true) : y ∈ xs := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_true] at ok
    cases ok with
    | inl h => rw [← of_decide_eq_true h];exact List.Mem.head _
    | inr h => exact List.Mem.tail _ (ih h)

structure Ready (b : Base) (f : Field) (v : Literal) : Prop where
  valid : v.accepted f.axis = true
  form : present f.axis v.option = v
  tag : Language.parts (extension b f v) = language b f v
  changed : ∃ y ∈ f.options, other f v = some y ∧ v.option ≠ y.option

theorem value {v f} (member : v ∈ Field.options f) (b) : Ready b f v := by
  have ok := (Values.checked_all _ _).mp (allReady b f) v member
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1.1,of_decide_eq_true ok.1.1.2,of_decide_eq_true ok.1.2,?_⟩
  have h := ok.2
  cases eq : other f v with
  | none => rw [eq] at h;cases h
  | some y =>
    rw [eq] at h
    have p := (Bool.and_eq_true _ _).mp h
    exact ⟨y,presentOption _ p.1,rfl,of_decide_eq_true p.2⟩

end JsProof.Objects.Intl.CollatorRequested
