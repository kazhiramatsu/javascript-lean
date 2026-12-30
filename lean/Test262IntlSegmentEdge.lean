import Test262IntlSegmentEdgeRead
import Test262IntlSegmentFields
import ObjectIntlSegmentEndpoints

/-!
Conditional endpoint results. The sole segmentation assumption is the number of spans, not their contents. Every admitted input has a witness partition, ruling out an empty assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentEdge
open Values Objects


open Intl.SegmentWalk
open IntlSegmentFields (Prepared prepared checkText texts allTexts good selected modeWord)
open Intl.Options.Choice (Initialized chosen)
open GeneratorMeta (V str)

def choices (many : Bool) : List V :=
  if many then [.undef,str "grapheme",str "word"] else IntlSegmentIndex.granularities

def options (many : Bool) : List (Option Granularity) :=
  if many then [none,some .grapheme,some .word] else [none,some .grapheme,some .word,some .sentence]

theorem visits (many) : IntlSegmentIndex.Visit.Holds (choices many) IntlSegmentIndex.Choice.valid := by
  apply IntlSegmentIndex.Visit.traversal
  · cases many <;> decide
  · cases many <;> kernel_rfl

def Shape (many : Bool) (ps : List Piece) : Prop :=
  if many then 2 ≤ ps.length else ps.length = 1

def room (many : Bool) (s : Text) := good s && (!many || decide (2 ≤ s.length))

theorem inhabited {many s} (ok : room many s = true) : ∃ ps, s = flatten ps ∧ Shape many ps := by
  rw [room,Bool.and_eq_true] at ok
  have pos := (IntlSegmentFields.valid ok.1).2.1
  rcases s with _|⟨x,xs⟩
  · exact (Nat.not_lt_zero _ pos).elim
  cases many with
  | false =>
    refine ⟨[⟨x,xs,false⟩],?_,rfl⟩
    rw [flatten,flatten,List.append_nil];rfl
  | true =>
    rcases xs with _|⟨y,ys⟩
    · cases ok.2
    · refine ⟨[⟨x,[],false⟩,⟨y,ys,false⟩],?_,Nat.le_refl _⟩
      rw [flatten,flatten,flatten,List.append_nil];rfl

def Boundary (many : Bool) (s : Text) :=
  (∃ ps, s = flatten ps ∧ Shape many ps) ∧
  ∀ g ps, s = flatten ps → Shape many ps →
    if many then Split g s ps else Single g s ps

inductive Checked (many : Bool) : List Text → Prop
  | nil : Checked many []
  | cons {s ss} : Prepared s → Boundary many s → Checked many ss → Checked many (s::ss)

theorem all {many ss} (ok : List.all ss (room many) = true) :
    Checked many ss ∧ List.all ss good = true := by
  induction ss with
  | nil => exact ⟨.nil,rfl⟩
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have h := ((Bool.and_eq_true _ _).mp ok.1).1
    obtain ⟨done,rest⟩ := ih ok.2
    refine ⟨.cons (prepared h) ⟨inhabited ok.1,?_⟩ done,?_⟩
    · intro g ps eq shape
      cases many with
      | false => exact single g s ps shape eq
      | true => exact splitAtEnds g s ps shape eq
    · rw [List.all_cons,Bool.and_eq_true]; exact ⟨h,rest⟩

def verify (p : Program) := decide (0 < p.inputs.length) &&
  decide (p.inputs.length ≤ Arrays.maxLength) && p.inputs.all (room p.breakable)

structure Passed (p : Program) : Prop where
  locales : IntlCanonical.PassedRow .omitted []
  settings : ∀ g ∈ options p.breakable,
    Initialized .granularity (selected g) (modeWord (g.getD .grapheme))
  outer : IntlSegmentIndex.Visit.Holds (choices p.breakable) IntlSegmentIndex.Choice.valid
  nonempty : 0 < p.inputs.length
  inner : IntlSegmentIndex.Visit.Holds (texts p.inputs) checkText
  observations : Checked p.breakable p.inputs

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  have done := all ok.2
  refine ⟨IntlCanonical.passed rfl,?_,visits _,ok.1.1,IntlSegmentIndex.Visit.traversal ?_
    (allTexts done.2),done.1⟩
  · intro g _
    apply chosen
    rcases g with _|g
    · kernel_rfl
    · cases g <;> kernel_rfl
  · rw [texts,List.length_map]; exact ok.1.2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSegmentEdge
