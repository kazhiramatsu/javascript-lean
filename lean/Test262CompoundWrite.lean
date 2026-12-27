import Test262CompoundWriteExecution

/-!
One strict Script. The observed post-expression read explicitly
follows any caught write failure. The getter is called again when
that result is asserted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundWrite
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)

inductive Verified (p : Program) (h : World) : Branch → Expect → World → Prop where
  | immediate : Verified p h (.skipped v) (.immediate v) h
  | side : Get call h target p.key obj h.nodes.length (.normal expected,t) →
      Verified p h (.skipped v) (.sideEffect expected) t
  | typeError : Verified p h .rejected (.throws none) h
  | caught : Get call h target p.key obj h.nodes.length (.normal expected,t) →
      Verified p h .rejected (.throws (some expected)) t

variable {p : Program} {h t : World} {b : Branch} {v : V} {expectation : Expect}

theorem observed_iff : p.observe h v = some t ↔
    Get call h target p.key obj h.nodes.length (.normal v,t) := by
  rw [Program.observe]
  constructor
  · intro ok
    obtain ⟨⟨out,y⟩,get,next⟩ := unpack ok
    cases out with
    | typeError | throwValue => cases next
    | normal found =>
      obtain ⟨_,matched,done⟩ := unpack next
      cases done
      rw [of_decide_eq_true (guarded matched)] at get
      exact get_iff.mpr get
  · intro proof
    refine repack (get_iff.mp proof) (repack (x := ()) ?_ rfl)
    rw [decide_eq_true (rfl : v = v)]; rfl

theorem verify_iff : verify p h b expectation = some t ↔ Verified p h b expectation t := by
  constructor
  · intro ok
    cases b with
    | skipped value =>
      cases expectation with
      | throws => cases ok
      | immediate expected =>
        rw [verify] at ok
        obtain ⟨_,eq,done⟩ := unpack ok
        cases done
        cases of_decide_eq_true (guarded eq)
        exact .immediate
      | sideEffect => exact .side (observed_iff.mp ok)
    | rejected =>
      cases expectation with
      | throws opt =>
        cases opt with
        | none => cases ok; exact .typeError
        | some => exact .caught (observed_iff.mp ok)
      | _ => cases ok
  · intro proof
    cases proof with
    | immediate => rw [verify,decide_eq_true (Eq.refl _)]; rfl
    | side get | caught get => exact observed_iff.mpr get
    | typeError => rfl

def Passed (p : Program) (t : World) : Prop :=
  ∃ start branch after, p.setup.prepare = some start ∧ Reached p start branch after ∧
    Objects.Compound.Executes p.actions p.op start (branch.out after) ∧
    Verified p after branch p.expected t

theorem run_iff : p.run = some t ↔ Passed p t := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨_,start,next⟩ := unpack ok
    obtain ⟨⟨_,_⟩,eval,done⟩ := unpack next
    have reached := evaluate_iff.mp eval
    exact ⟨_,_,_,start,reached,reached.executed,verify_iff.mp done⟩
  · rintro ⟨_,_,_,start,reached,_,done⟩
    exact repack start (repack (evaluate_iff.mpr reached) (verify_iff.mpr done))


theorem check_iff {p : Program} : p.check = true ↔ ∃ last, Passed p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  strict = true ∧ ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) : Pass true (script true src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨rfl,ts,p,h,lexedWith lexAll bind comment lex true,read,ok⟩
end JsProof.Test262.CompoundWrite
