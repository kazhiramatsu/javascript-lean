import Test262AssignmentCloseLoop

/-!
The full source certificate checks the getter count or all for-of
iterations and binds the capture to the same script in each mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment
open CompoundAccess (require_eq)

def Program.run (strict : Bool) (p : Program) : Option World := do
  let (f,h) ← start p.trigger
  match p.test with
  | .getter s expected =>
    let t ← trial strict f (put h counter (num 0)) (.fail s)
    let n ← ObjectBox.lookup t counter
    guard (decide (n = num expected))
    return t
  | .methods items =>
    let (a,t) ← array h items
    loop strict f a items.length 0 t

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (strict : Bool) (p : Program) (z : World) : Prop :=
  ∃ f h, start p.trigger = some (f,h) ∧
    match p.test with
    | .getter s expected =>
      Trial strict f (put h counter (num 0)) (.fail s) z ∧
      ObjectBox.lookup z counter = some (num expected)
    | .methods items =>
      ∃ a t, array h items = some (a,t) ∧ Reached strict f a items.length 0 t z

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run Passed
  constructor
  · intro ok
    obtain ⟨⟨f,s⟩,setup,rest⟩ := unpack ok
    refine ⟨f,s,setup,?_⟩
    cases test : p.test with
    | getter reason n =>
      rw [test] at rest
      obtain ⟨_,run,rest⟩ := unpack rest
      obtain ⟨_,read,rest⟩ := unpack rest
      obtain ⟨_,eq,done⟩ := unpack rest
      cases done
      rw [of_decide_eq_true (guarded eq)] at read
      exact ⟨trial_iff.mp run,read⟩
    | methods items =>
      rw [test] at rest
      obtain ⟨⟨_,_⟩,build,ran⟩ := unpack rest
      exact ⟨_,_,build,loop_iff.mp ran⟩
  · rintro ⟨f,s,setup,ok⟩
    refine repack setup ?_
    cases test : p.test with
    | getter reason n =>
      rw [test] at ok
      obtain ⟨run,read⟩ := ok
      exact repack (trial_iff.mpr run) (repack read (repack (require_eq rfl) rfl))
    | methods items =>
      rw [test] at ok
      obtain ⟨_,_,build,ran⟩ := ok
      exact repack build (loop_iff.mpr ran)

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
end JsProof.Test262.AssignmentClose
