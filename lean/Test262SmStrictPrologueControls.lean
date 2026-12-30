import Test262SmStrictPrologueChecks
import Test262FunctionNewRealm

/-!
Separate projection for successful uninvoked declarations. Script declaration instantiation creates the nonconfigurable binding, sloppy direct eval creates the deletable one, and the constructor's inner declarations remain dormant until a call. The anonymous result persists through an empty completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPrologue
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictLegacy (Sequence Atom Admissible Decoded decoded_iff)

open SmStrictSyntax (identity block prepared)
open GeneratorMeta (key)
open FunctionNew (Store ordinary start ordinaryPrototype ordinaryFunction)

-- The legacy spelling is inside a function that the program never calls.
-- The numeric expression terminates its prologue and the nested g starts
-- its own one. No global "g" is installed at either point.
def dormant (name : String) :=
  Sequence.declare name (.atom .number (.atom .escaped
    (.declare "g" (.atom .directive .done) .done))) .done

theorem valid (name) : Admissible ((dormant name).mode false) (dormant name) :=
  SmStrictLegacy.legal_iff.mp rfl

theorem invalid (name) : ¬ Admissible ((dormant name).mode true) (dormant name) :=
  SmStrictLegacy.wrong_iff.mp rfl

def matchesName (name : String) : Sequence → Bool
  | .declare n (.atom .number (.atom .escaped
      (.declare m (.atom .directive .done) .done))) .done =>
    decide (n = name ∧ m = "g")
  | _ => false

theorem matches_iff {name q} : matchesName name q = true ↔ q = dormant name := by
  constructor
  · intro h
    unfold matchesName at h
    split at h
    · obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
      rfl
    · cases h
  · rintro rfl
    exact decide_eq_true (show name = name ∧ "g" = "g" from ⟨rfl,rfl⟩)

def recognized (name : String) (s : Text) :=
  match SmStrictLegacy.inner s with
  | none => false
  | some x => matchesName name x

theorem recognized_iff {s name} :
    recognized name s = true ↔ Decoded s (dormant name) := by
  unfold recognized
  rw [← decoded_iff]
  cases SmStrictLegacy.inner s with
  | none => constructor <;> intro h <;> cases h
  | some x => rw [Option.some.injEq];exact matches_iff

structure Global where
  heap : Store
  properties : Object

def fresh : Global := ⟨start,{}⟩

def install (name : String) (deletable : Bool) (g : Global) : Global :=
  let (i,t) := ordinary g.heap name 0
  ⟨t,{g.properties with properties :=
    (key name,Descriptor.data (.object i) true true deletable)::g.properties.properties}⟩

def before := install "notAnError3" false fresh
def after := install "notAnError1" true before

-- The only successful eval in these controls is a new name at Script
-- scope. Dynamic Function code only allocates an anonymous callable.
def evaluator : EvalResult.Engine Unit Global where
  parse s := if recognized "notAnError1" s then some (.body false ()) else none
  eval direct strict _ h :=
    if direct && !strict && (h.properties.own (key "notAnError1")).isNone then
      some (.empty,install "notAnError1" true h)
    else none

def produced := ordinary after.heap "anonymous" 0

def endState : Global := ⟨produced.2,after.properties⟩

def Observations (g : Global) (i : Nat) :=
  g.properties.own (key "notAnError3") = some (.data (.object 5) true true false) ∧
  g.properties.own (key "notAnError1") = some (.data (.object 7) true true true) ∧
  g.properties.own (key "notAnError2") = none ∧ g.properties.own (key "g") = none ∧
  g.heap.node 5 = some (ordinaryFunction "notAnError3" 0 4) ∧
  g.heap.node 7 = some (ordinaryFunction "notAnError1" 0 6) ∧
  after.heap.node i = none ∧ g.heap.node i = some (ordinaryFunction "anonymous" 0 8) ∧
  g.heap.node 8 = some (ordinaryPrototype i)

theorem registered : Observations endState produced.1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def controls (c : Controls) :=
  recognized "notAnError1" c.first && recognized "notAnError2" (block c.second) &&
    matchesName "notAnError3" c.third

def Successful (c : Controls) :=
  Decoded c.first (dormant "notAnError1") ∧
  Decoded (block c.second) (dormant "notAnError2") ∧
  c.third = dormant "notAnError3" ∧
  Admissible (c.third.mode false) c.third ∧
  Admissible false (dormant "notAnError1") ∧ Admissible false (dormant "notAnError2") ∧
  EvalResult.Performs evaluator true ⟨false,true⟩ (.primitive (.text c.first))
    before (.normal .undef) after ∧
  DynamicFunction.Prepared identity identity () [c.second] (.ok ⟨[],c.second⟩,()) ∧
  Observations endState produced.1

theorem successful_iff {c} : controls c = true ↔ Successful c := by
  rw [controls,Bool.and_eq_true,Bool.and_eq_true,recognized_iff,recognized_iff,matches_iff]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    have parsed : evaluator.parse c.first = some (.body false ()) := by
      simp only [evaluator,recognized_iff.mpr a,↓reduceIte]
    exact ⟨a,b,e,by rw [e];exact valid _,valid _,valid _,.complete (text:=c.first) (c:=.empty)
      rfl rfl parsed rfl,prepared _,registered⟩
  · rintro ⟨a,b,e,_⟩; exact ⟨⟨a,b⟩,e⟩

end JsProof.Test262.SmStrictPrologue
