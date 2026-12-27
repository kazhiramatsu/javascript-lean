import Test262ClassDynamicSteps

/-!
The caller's strictness does not alter these class declarations or the
separately parsed dynamic bodies. The profile assumes unmodified intrinsics
and a host that permits string compilation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def Test.run (family : Family) (r : Result) : Test → Option Graph
  | .property label probe => verified r (.string label) probe
  | .prototype n has probe => inspect r n has probe
  | .call x y => if family = .ordinary then ClassDynamic.call r x y else none
  | .steps x a b => if family = .generator then ClassDynamic.steps r x a b else none
  | .instanceOf => inherits r

def Observed (family : Family) (r : Result) (t : Graph) : Test → Prop
  | .property label probe => Verified r (.string label) probe t
  | .prototype n has probe => Inspected r n has probe t
  | .call x y => family = .ordinary ∧ Applied r.code x (num y) ∧ t = r.graphOf
  | .steps x a b => family = .generator ∧ Steps r x a b t
  | .instanceOf => Inherits r t

def Program.run (p : Program) : Option Graph := do
  p.test.run p.family (← p.construct)

def Program.accept (helpers : Bool) (p : Program) :=
  decide (p.test.helper = helpers) && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) :=
  p.test.helper = helpers ∧ ∃ r t, Constructed p r ∧ Observed p.family r t p.test

variable {family : Family} {r : Result} {test : Test} {t : Graph}
  {helpers : Bool} {p : Program}

theorem observed_iff : test.run family r = some t ↔ Observed family r t test := by
  cases test with
  | property _ _ => exact verified_iff
  | prototype _ _ _ => exact inspect_iff
  | instanceOf => exact inherits_iff
  | call x y =>
    cases family with
    | ordinary => exact ⟨fun ok => ⟨rfl,call_iff.mp ok⟩,fun ok => call_iff.mpr ok.2⟩
    | generator => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad.1)⟩
  | steps x a b =>
    cases family with
    | ordinary => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad.1)⟩
    | generator => exact ⟨fun ok => ⟨rfl,steps_iff.mp ok⟩,fun ok => steps_iff.mpr ok.2⟩

theorem run_iff : p.run = some t ↔ ∃ r, Constructed p r ∧ Observed p.family r t p.test := by
  constructor
  · intro ok
    obtain ⟨_,made,done⟩ := unpack ok
    exact ⟨_,constructed_iff.mp made,observed_iff.mp done⟩
  · rintro ⟨_,made,done⟩
    exact repack (constructed_iff.mpr made) (observed_iff.mpr done)

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨helper,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok; cases ok
    | some t =>
      obtain ⟨_,made,done⟩ := run_iff.mp ran
      exact ⟨helper,_,t,made,done⟩
  · rintro ⟨helper,r,t,made,done⟩
    have ran : p.run = some t := run_iff.mpr ⟨r,made,done⟩
    exact ⟨helper,by rw [ran];rfl⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.ClassDynamic
