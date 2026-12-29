import Test262AnnexLocal

/-!
Two distinct observable departures from the Annex B.3.2 replacement test. The inner var would overlap the outer lexical declaration. Replacing one duplicate by a var leaves its lexical sibling in the very same block. The extra publication semantics are isolated to contrast proofs and do not alter the standard source model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)

namespace Contrast

/-- Alternative copy selection only. The same lexical allocation and
call implementation is used on both paths. -/
def overwritten (a b : Nat) : Option (List V) := do
  let s ← prepare .caller [] .block {}
  let t ← enterBlock .caller [] (outer a) s
  let u ← enterBlock .caller [] (outer b) t
  pure [← invoke u (← get u .caller .f)]

theorem writes_twice (a b : Nat) : overwritten a b = some [num b] := by
  let s : State := {locals := {main := some .undef}}
  let t := { (allocate s (.number a)).2 with locals :=
    {main := some (.object (allocate s (.number a)).1)} }
  let u := { (allocate t (.number b)).2 with locals :=
    {main := some (.object (allocate t (.number b)).1)} }
  have inner : enterBlock .caller [] (outer b) t = some u := rfl
  have made := enter_iff.mp inner
  change (do pure [← invoke u (← get u .caller .f)]) = _
  rw [made.published (fun _ h => nomatch h)]
  change (do pure [← invoke u (enter t (outer b).result).localF]) = _
  rw [made.call]
  rfl

def differs (a b : Nat) :=
  nested a b = some [num a] ∧ overwritten a b = some [num b] ∧
  Properties.same (num a) (num a) = true ∧ Properties.same (num b) (num a) = false

theorem detected (a b : Nat) (diff : Properties.same (num b) (num a) = false) :
    differs a b :=
  ⟨nest a b,writes_twice a b,(Properties.same_iff ..).mpr rfl,diff⟩

structure Observation where
  descriptor : Option Objects.Descriptor
  completion : V
  deriving DecidableEq

def standard (selection : Bool) : Option Observation := do
  let s ← doubleBlock selection {}
  pure ⟨s.globals.own (key "a"),.undef⟩

def atEntry : State := {}
def prior := named atEntry "a"
def later := named prior.2 "a"
def published : V := .object later.1

/-- The extra alias is present even if no case is chosen. In the block
both declarations read back the last initialized lexical binding. -/
def extra (selection : Bool) : Option Observation := do
  let alias ← LexicalDynamic.declare atEntry.globals (key "a") false
  let lexical ← if selection then install 1 .undef (reserve 1 false []) else some []
  let both ← repeated 0 (.object prior.1) published lexical
  if selection then
    let x ← cell 1 both
    guard (GeneratorMeta.strict x (num 1) = false)
    guard (GeneratorMeta.strict x (num 2) = false)
    pure ⟨alias.own (key "a"),.undef⟩
  else
    let before ← AnnexEval.overwrite alias "a" (← cell 0 both)
    let copy ← cell 0 both
    let after ← AnnexEval.overwrite before "a" copy
    pure ⟨after.own (key "a"),copy⟩

def expected (selection : Bool) :=
  if selection then Objects.Value.undef else published

theorem distinct (selection) :
    standard selection = some ⟨none,.undef⟩ ∧
    extra selection = some ⟨some (.data (expected selection) true true false),expected selection⟩ ∧
    standard selection ≠ extra selection := by
  have spec : standard selection = some ⟨none,.undef⟩ := by cases selection <;> rfl
  have alt : extra selection =
      some ⟨some (.data (expected selection) true true false),expected selection⟩ :=
    by cases selection <;> rfl
  exact ⟨spec,alt,by rw [spec,alt];intro eq;cases eq⟩

theorem callable_last : prior.1 < later.1 ∧ later.2.functions.typeof published = "function" ∧
    invoke later.2 published = some .undef ∧
    ∃ o, later.2.functions.heap.node later.1 = some o ∧
      o.own (key "name") = some (.data (str "a") false false true) ∧
      o.prototype = some GeneratorMeta.functionProto :=
  ⟨(no_alias false {}).2.2.2,rfl,(callable prior.2 "a").1,_,rfl,rfl,rfl⟩

def ordinary (p : Program) : Bool :=
  checkKind false p &&
  match p.topic with
  | .arguments _ | .guarded _ => true
  | _ => false

def divergence (p : Program) : Bool :=
  checkKind false p &&
  match p.topic with
  | .enclosed a b => !Properties.same (num b) (num a)
  | _ => false

def diagnostic (p : Program) : Bool :=
  checkKind false p &&
  match p.topic with
  | .duplicate _ => true
  | _ => false

def Diverges (src : String) :=
  Pass false false src ∧ ∃ ts p a b, LexedWith lex false src ts ∧
    readProgram ts = some (p,[]) ∧ p.topic = .enclosed a b ∧
    p.expected.map Literal.value = [num a] ∧ differs a b

def Diagnosed (src : String) :=
  Pass false false src ∧ ∃ ts p selection, LexedWith lex false src ts ∧
    readProgram ts = some (p,[]) ∧ p.topic = .duplicate selection ∧ p.expected = [] ∧
    standard selection = some ⟨none,.undef⟩ ∧
    extra selection = some ⟨some (.data (expected selection) true true false),expected selection⟩ ∧
    standard selection ≠ extra selection

theorem ordinary_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : ordinary p = true) : Pass false false (script false raw) := by
  rw [ordinary,Bool.and_eq_true] at ok
  exact pass_sloppy bind comment tokens parsed ok.1

theorem divergent {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : divergence p = true) : Diverges (script false raw) := by
  rw [divergence,Bool.and_eq_true] at ok
  obtain ⟨yes,branch⟩ := ok
  have eval := (check_iff.mp yes).2.2
  cases h : p.topic <;> rw [h] at branch <;> try cases branch
  rename_i a b
  rw [h] at eval
  exact ⟨pass_sloppy bind comment tokens parsed yes,ts,p,a,b,
    lexedWith lex bind comment tokens false,consumed parsed,h,
    congrArg Output.readings eval.symm,detected a b (Bool.not_eq_true' _ |>.mp branch)⟩

theorem diagnosed {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : diagnostic p = true) : Diagnosed (script false raw) := by
  rw [diagnostic,Bool.and_eq_true] at ok
  obtain ⟨yes,branch⟩ := ok
  have eval := (check_iff.mp yes).2.2
  cases h : p.topic <;> rw [h] at branch <;> try cases branch
  rename_i selected
  have empty : p.expected = [] := by
    have none := congrArg Output.readings eval
    rw [h] at none
    change [] = p.expected.map Literal.value at none
    cases hp : p.expected with
    | nil => rfl
    | cons => rw [hp] at none;cases none
  exact ⟨pass_sloppy bind comment tokens parsed yes,ts,p,selected,
    lexedWith lex bind comment tokens false,consumed parsed,h,empty,distinct selected⟩

end Contrast

end JsProof.Test262.AnnexLocal
