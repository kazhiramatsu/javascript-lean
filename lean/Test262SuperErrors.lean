import Test262SuperErrorsUnbound

/-!
Full-source receipts carry an actual SuperProperty evaluation, a distinct
outer ReferenceError, or two super assignments around a successful freeze.
Ineligible syntax, unexpected exceptions and mismatched observations fail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def access (strict : Bool) (host : Host) (fault : Fault) (expected : Expected) :
    Option World := do
  let p ← prepare host strict fault
  let (status,t) ← failure p fault
  let (err,w) ← catchError t status
  guard (expected.agrees w err p.thrown)
  return w

def Accessed (strict : Bool) (host : Host) (fault : Fault) (expected : Expected) (w : World) :=
  ∃ plan status t err, prepare host strict fault = some plan ∧
    Stage plan fault (status,t) ∧ plan.evaluate = some (status,t) ∧
    catchError t status = some (err,w) ∧ expected.agrees w err plan.thrown = true

theorem access_iff {strict : Bool} {host : Host} {fault : Fault} {expected : Expected} {w : World} :
    access strict host fault expected = some w ↔ Accessed strict host fault expected w := by
  constructor
  · intro ok
    unfold access at ok
    obtain ⟨plan,built,ok⟩ := unpack ok
    obtain ⟨⟨status,t⟩,ran,ok⟩ := unpack ok
    obtain ⟨⟨err,_⟩,caught,ok⟩ := unpack ok
    obtain ⟨_,agrees,done⟩ := unpack ok
    cases done
    exact ⟨plan,status,t,err,built,failure_iff.mp ran,(failure_iff.mp ran).evaluated,
      caught,guarded agrees⟩
  · rintro ⟨_,_,_,_,built,stage,_,caught,ok⟩
    unfold access
    refine repack built (repack (failure_iff.mpr stage) (repack caught ?_))
    dsimp only
    rw [ok];rfl

def Program.run (strict : Bool) : Program → Option World
  | .access host f expected => SuperErrors.access strict host f expected
  | .unbound n expected => SuperErrors.unbound n expected
  | .frozen host f => do
    let (s,h) ← frame host false strict initial
    f.run s h

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true
def Program.sloppy (p : Program) := p.check false && !p.check true
def Program.strictOnly (p : Program) := p.check true && !p.check false

def Passed (strict : Bool) : Program → World → Prop
  | .access host f expected,w => Accessed strict host f expected w
  | .unbound n expected,w => Unbound n expected w
  | .frozen host f,w =>
    ∃ s h, frame host false strict initial = some (s,h) ∧ s.home = s.self ∧
      s.strict = host.strict strict ∧ f.Passed s h w

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  cases p with
  | access => exact access_iff
  | unbound => exact unbound_iff
  | frozen host f =>
    rw [Program.run]
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ready,ran⟩ := unpack ok
      exact ⟨_,_,ready,(entered ready).1,(entered ready).2.1,freeze_iff.mp ran⟩
    · rintro ⟨_,_,ready,_,_,ran⟩
      exact repack ready (freeze_iff.mpr ran)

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

theorem passSloppy {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.sloppy = true) : Pass false (script false src) := by
  rw [Program.sloppy,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.strictOnly = true) : Pass true (script true src) := by
  rw [Program.strictOnly,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1
end JsProof.Test262.SuperErrors
