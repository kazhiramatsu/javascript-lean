import ObjectIntlRegionQuery

/-!
Data only determine which candidate is reached, whether
the selected override has a lookup entry, and whether adjacent
reference values can be distinguished. The subject's agreement with
the reference is derived, never included in the data premises.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Region
open Values (Text)
open Options (ascii)

def Usable (d : World) (s : ServicePart) (cs : List Candidate) :=
  ∃ c, search d s cs = some c ∧
    ¬(s = .week ∧ !c.subject.valid) ∧ Available d s c.subject

theorem selected {d s} {cs : List Candidate} (ok : cs.all (Candidate.route s) = true)
    (data : Usable d s cs) :
    ∃ c, Looked d s cs (some c) ∧ c ∈ cs ∧
      d.query s c.baseline ≠ d.read s c.reference ∧ Equal d s c.toPair := by
  obtain ⟨c,found,recognized,available⟩ := data
  have path := looked d s cs
  rw [found] at path
  obtain ⟨hit,neq⟩ := path.selected
  have valid := (Values.checked_all _ _).mp ok c hit
  rw [Candidate.route,ite_eq_right recognized] at valid
  exact ⟨c,path,hit,neq,equal valid available⟩

inductive Distinguished (d : World) (s : ServicePart) : List Pair → Prop where
  | single : Distinguished d s [p]
  | next : d.read s p.reference ≠ d.read s q.reference →
      Distinguished d s (q::ps) → Distinguished d s (p::q::ps)

def Prepared (d : World) (s : ServicePart) (ps : List Pair) :=
  Distinguished d s ps ∧ ∀ p ∈ ps, Available d s p.subject

theorem ordered {d s} {ps : List Pair} (ok : ps.all (Pair.verified s) = true)
    (data : Prepared d s ps) :
    Distinguished d s ps ∧ ∀ p ∈ ps, Equal d s p :=
  ⟨data.1,fun p hit => equal ((Values.checked_all _ _).mp ok p hit) (data.2 p hit)⟩

structure Compare where
  region : Text
  first : Text
  second : Text
  deriving Repr, Lean.ToExpr

def Compare.differs (d : World) (c : Compare) :=
  let answer := d.read .hours ⟨ascii "und",c.region⟩
  decide (d.read .hours ⟨c.first,c.region⟩ ≠ answer ∨ d.read .hours ⟨c.second,c.region⟩ ≠ answer)

def run (d : World) : List Compare → Option Compare
  | [] => none
  | c::cs => if c.differs d then some c else run d cs

/-- Distinct first-choice hours in CLDR 49 for fr_CA and CA.
The rest of either preference list remains unconstrained. -/
structure TimeData (d : World) : Prop where
  canadian : ∃ xs, d.cycles ⟨ascii "und",ascii "ca"⟩ = some (.h12::xs)
  french : ∃ ys, d.cycles ⟨ascii "fr",ascii "ca"⟩ = some (.h23::ys)

def languages : Compare := ⟨ascii "ca",ascii "fr",ascii "en"⟩

theorem found {d : World} (td : TimeData d) (tail : List Compare) :
    languages.differs d = true ∧ run d (languages::tail) = some languages := by
  obtain ⟨xs,us⟩ := td.canadian
  obtain ⟨ys,fr⟩ := td.french
  have different : d.read .hours ⟨ascii "fr",ascii "ca"⟩ ≠
      d.read .hours ⟨ascii "und",ascii "ca"⟩ := by
    rw [World.read,World.read,fr,us]
    intro h
    cases h
  have hit : languages.differs d = true := decide_eq_true (Or.inl different)
  exact ⟨hit,by rw [run,hit]; rfl⟩

end JsProof.Objects.Intl.Region
