import Test262SmGeneratorRuntimeProgram

/-!
Given HostHasSourceTextAvailable and HostEnsureCanCompileStrings with a pristine realm, discharge all comparisons and checked SyntaxErrors. No function body created by GeneratorFunction is resumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRuntime
open Objects
open Values (Text Number)
open GeneratorMeta (V key num str flag ascii unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight finish textToken numberToken)
open SmGeneratorSyntax (directive rescan Recovered recovered)

def approved (p : Program) :=
  exercised p && expected p.expectedNames && Text.equal (ascii literal) p.declaration &&
    p.events.all accepted && Text.equal (ascii (declared.typeof (.object 5))) p.sharedType &&
    Text.equal (ascii (declared.typeof (.object 18))) p.localType

def Different :=
  let (a,h) := other.generator "" {}
  let (b,t) := h.generator "" {}
  let (c,u) := t.generator "" {}
  ∃ x y z, Data h a (key "prototype") (.object x) ∧
    Data t b (key "prototype") (.object y) ∧ x ≠ y ∧
    Data u c (key "prototype") (.object z) ∧ z ≠ 18 ∧ u.heap.node 18 = some GeneratorMeta.prototypeObject

theorem distinct : Different :=
  generator_prototypes (w:=other) (i:=18) (o:=GeneratorMeta.prototypeObject) rfl

structure Runs (p : Program) : Prop where
  checks : exercised p = true
  roots : Roots declared
  instances : Tests declared
  relations : Relations
  descriptorLoop : ComparedNames
  propertyNames : ∃ values, Sorted (names common) values ∧ Sorted p.expectedNames values
  original : displayed true (ascii literal) = some p.declaration
  constructors : ∃ t, Trace p.events HarnessSelf.initial t
  perFunction : Different
  baseType : ascii (declared.typeof (.object 5)) = p.sharedType
  prototypeType : ascii (declared.typeof (.object 18)) = p.localType

theorem Runs.fresh_errors (ok : Runs p) : ∃ t, SmCaught.Checks 2 HarnessSelf.initial t := by
  obtain ⟨t,tr⟩ := ok.constructors
  have count := tr.count
  have n : errors p.events = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.checks).2
  rw [n] at count
  exact ⟨_,count⟩

theorem approved_iff : approved p = true ↔ Runs p := by
  simp only [approved,Bool.and_eq_true,Text.equal_iff,expected_iff,
    trace_iff _ SmCaught.initial]
  constructor
  · rintro ⟨⟨⟨⟨⟨checked,ns⟩,s⟩,tr⟩,a⟩,b⟩
    exact ⟨checked,declared_roots,tested,related,compared,ns,(exact_display _ _).mpr s,
      tr,distinct,a,b⟩
  · intro ok
    exact ⟨⟨⟨⟨⟨ok.checks,ok.propertyNames⟩,(exact_display _ _).mp ok.original⟩,
      ok.constructors⟩,ok.baseType⟩,ok.prototypeType⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmGeneratorRuntime
