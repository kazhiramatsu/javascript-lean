import Test262TemplateDisplayMatch

/-!
Both matcher reads happen before the final assertion. The two state
projections share only a primitive string, which must be committed to
the global e binding even on the assertion mismatch path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateDisplay
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open Objects.RegExpDisplay (Render Original)
open ArrowTemplate (Equivalent equivalent_iff plain readSource Query initial first second)
open StringScripts (World)
open TemplateSteps

structure Program where
  a : Division.Probe
  b : Division.Probe
  c : Division.Probe
  d : Division.Probe
  deriving Lean.ToExpr, Repr

def Program.tests (p : Program) := [p.a,p.b,p.c,p.d]
def globals := beginScript ["a","b","c","d","e"]

def prepare (p : Program) : Option (Store × Object) := do
  let h ← Division.run globals p.tests
  let g ← h.node globalId
  guard (g.own (key "e") = some (.data .undef true true false))
  pure (h,g)

def Prepared (p : Program) (h : Store) (g : Object) :=
  Division.ComparedAll p.tests globals h ∧ h.node globalId = some g ∧
  g.own (key "e") = some (.data .undef true true false)

theorem prepared_iff : prepare p = some (h,g) ↔ Prepared p h g := by
  constructor
  · intro ok
    obtain ⟨_,done,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    cases ok
    exact ⟨Division.run_iff.mp done,node,allowed slot⟩
  · rintro ⟨done,node,slot⟩
    exact repack (Division.run_iff.mpr done) (repack node (repack (permit slot) rfl))

inductive Result where
  | complete
  | mismatch (actual : Text)
  deriving Repr, DecidableEq

def actual (s : Text) := Objects.Value.primitive (.text s)
def expected := ascii "ab"

def committed (h : Store) (g : Object) (s : Text) :=
  h.setNode globalId (g.put (key "e") (.data (actual s) true true false))

theorem assignment (ok : Prepared p h g) (s : Text) :
    write h "e" (actual s) = some (committed h g s) ∧
    TemplateSteps.read (committed h g s) "e" = some (actual s) := by
  have placed : write h "e" (actual s) = some (committed h g s) := by
    rw [write,ok.2.1]
    dsimp only [Bind.bind,Option.bind,VariableGlobal.write,VariableGlobal.Reference.target]
    rw [LexicalDynamic.put,ok.2.2]
    rfl
  exact ⟨placed,(readback placed).1⟩

def execute (p : Program) (r : Render) : Option (Result × Store × World) := do
  let (h,_) ← prepare p
  let (s,u) ← observe r initial
  let t ← write h "e" (actual s)
  let v ← TemplateSteps.read t "e"
  let status := if Test262.Properties.same v (actual expected) then
      Result.complete else Result.mismatch s
  pure (status,t,u)

def report (r : Render) := if text r = expected then Result.complete else Result.mismatch (text r)

theorem follows (a : Prepared p h g) (b : Admitted r) :
    execute p r = some (report r,committed h g (text r),second) := by
  refine repack (prepared_iff.mpr a) (repack (observation b)
    (repack (assignment a _).1 (repack (assignment a _).2 ?_)))
  have same : Test262.Properties.same (actual (text r)) (actual expected) = true ↔
      text r = expected := by
    rw [Test262.Properties.same_iff]
    exact ⟨fun eq => Datum.text.inj (Objects.Value.primitive.inj eq),fun eq => by rw [eq]⟩
  by_cases yes : text r = expected
  · rw [report,ite_eq_left yes,ite_eq_left (same.mpr yes)]
    rfl
  · rw [report,ite_eq_right yes,ite_eq_right (fun hit => yes (same.mp hit))]
    rfl

theorem criterion (a : Prepared p h g) (b : Admitted r) :
    (∃ t u, execute p r = some (.complete,t,u)) ↔ text r = expected := by
  rw [follows a b]
  constructor
  · rintro ⟨t,u,eq⟩
    by_cases good : text r = expected
    · exact good
    · rw [report,ite_eq_right good] at eq; cases eq
  · intro good
    rw [report,ite_eq_left good]
    exact ⟨_,_,rfl⟩

def Universal (p : Program) := ∀ r, Admitted r → ∃ t u, execute p r = some (.complete,t,u)

theorem not_universal (a : Prepared p h g) : ¬ Universal p := by
  intro always
  have eq := (criterion a escaped_first.1).mp (always _ escaped_first.1)
  cases eq

def check (p : Program) := (prepare p).isSome

structure Findings (p : Program) (h : Store) (g : Object) : Prop where
  numbers : Prepared p h g
  specified : ∀ r, Admitted r → execute p r = some (report r,committed h g (text r),second)
  condition : ∀ r, Admitted r → ((∃ t u, execute p r = some (.complete,t,u)) ↔ text r = expected)
  accesses : ∀ r, ∃ a x b y, Query r left initial a x (r left) first ∧
    Query r right first b y (r right) second ∧ a.id ≠ b.id
  ordinary : Admitted plain ∧ execute p plain = some (.complete,committed h g expected,second)
  changedA : Admitted leftOther ∧
    execute p leftOther = some (.mismatch (text leftOther),committed h g (text leftOther),second)
  changedB : Admitted rightOther ∧
    execute p rightOther = some (.mismatch (text rightOther),committed h g (text rightOther),second)
  notAll : ¬ Universal p

theorem findings (ok : Prepared p h g) : Findings p h g :=
  ⟨ok,fun _ => follows ok,fun _ => criterion ok,getters,⟨plain_valid,follows ok plain_valid⟩,
   ⟨escaped_first.1,follows ok escaped_first.1⟩,⟨escaped_second.1,follows ok escaped_second.1⟩,
   not_universal ok⟩

theorem check_iff : check p = true ↔ ∃ h g, Findings p h g := by
  constructor
  · intro ok
    cases hit : prepare p with
    | none => rw [check,hit] at ok; cases ok
    | some pair =>
      obtain ⟨h,g⟩ := pair
      exact ⟨_,_,findings (prepared_iff.mp hit)⟩
  · rintro ⟨_,_,evidence⟩
    rw [check,prepared_iff.mpr evidence.numbers]; rfl

end JsProof.Test262.TemplateDisplay
