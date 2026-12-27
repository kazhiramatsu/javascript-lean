import Test262ClassPrivateBaseRun

/-!
A complete sequence of calls is checked in both Script modes.
Class methods always run with strict this binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

def Program.run (_ : Bool) (p : Program) : Option World := do
  let h ← p.initialize
  let u ← runAll p ⟨h,p.initial,0⟩ p.calls
  return u.heap

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (_ : Bool) (p : Program) (h : World) :=
  ∃ installed final, Classes.declare CompoundPrivate.applyCode standard p.decl =
      some (.normal (),installed) ∧
    Runs p ⟨installed,p.initial,0⟩ p.calls final ∧ final.heap = h

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  constructor
  · intro ok
    obtain ⟨installed,entry,next⟩ := unpack ok
    obtain ⟨u,ran,done⟩ := unpack next
    cases done
    exact ⟨installed,u,initialize_iff.mp entry,runAll_iff.mp ran,rfl⟩
  · rintro ⟨_,_,entry,ran,rfl⟩
    exact repack (initialize_iff.mpr entry) (repack (runAll_iff.mpr ran) rfl)

theorem Passed.finalCount (ok : Passed strict p h) :
    ∃ installed, p.initialize = some installed ∧
      Runs p ⟨installed,p.initial,0⟩ p.calls ⟨h,p.initial+p.calls.length*3,p.calls.length⟩ := by
  obtain ⟨installed,⟨u,k,n⟩,entry,ran,rfl⟩ := ok
  obtain ⟨counts,ids⟩ := ran.counted
  change k = p.initial + p.calls.length*3 at counts
  change n = 0+p.calls.length at ids
  rw [Nat.zero_add] at ids
  rw [counts,ids] at ran
  exact ⟨_,initialize_iff.mpr entry,ran⟩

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
end JsProof.Test262.ClassPrivateBase
