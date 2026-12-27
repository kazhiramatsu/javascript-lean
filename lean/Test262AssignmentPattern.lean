import Test262AssignmentPatternLaws

/-!
The direct and parenthesized forms use the same pair semantics. The
reset between them executes as a right-associated assignment chain.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentPattern
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open CompoundAccess (require_eq)
open AssignmentVariable (Expr Command Link Steps)

def Passed (strict : Bool) (p : Program) (z : World) : Prop :=
  ∃ h u w v t s r, AssignmentVariable.Instantiates AssignmentVariable.initial declarations h ∧
    Link strict (.binding "value") h u w v t ∧ define p u = some (.normal v,w) ∧
    Round strict p.field t p.first s ∧ reset.Ran strict s r ∧ Round strict p.field r p.second z

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨_,prepare,ok⟩ := unpack ok
    obtain ⟨⟨status,_⟩,write_,ok⟩ := unpack ok
    cases status <;> try cases ok
    obtain ⟨_,_,link,defined⟩ := AssignmentVariable.link_iff.mp write_
    obtain ⟨_,round1,ok⟩ := unpack ok
    obtain ⟨_,cleared,round2⟩ := unpack ok
    exact ⟨_,_,_,_,_,_,_,AssignmentVariable.prepare_iff.mp prepare,link,defined,
      assign_iff.mp round1,AssignmentVariable.step_iff.mp cleared,assign_iff.mp round2⟩
  · rintro ⟨_,_,_,_,_,_,_,prepare,link,defined,round1,cleared,round2⟩
    exact repack (AssignmentVariable.prepare_iff.mpr prepare)
      (repack (AssignmentVariable.link_iff.mpr ⟨_,_,link,defined⟩)
        (repack (assign_iff.mpr round1)
          (repack (AssignmentVariable.step_iff.mpr cleared) (assign_iff.mpr round2))))

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.AssignmentPattern
