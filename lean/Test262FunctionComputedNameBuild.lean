import Test262FunctionComputedNameMembers

/-! Object creation followed by class definition. The key expressions are constants and have no effects. Class methods go on the prototype, while arrow-field evaluation is deferred to construction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (Hosts State blank)

def obj := blank.h.nodes.length
def objectHosts : Hosts := ⟨obj,none⟩
def objectState := (blank.allocate { prototype:=some 0 }).2

def plainObject (es : List Entry) := install objectHosts es objectState

theorem object_made {es s} (ok : plainObject es = some s) :
    blank.h.node obj = none ∧ objectState.h.node obj = some { prototype:=some 0 } ∧
    Entries objectHosts es objectState s := ⟨rfl,rfl,installed ok⟩

def methods (es : List Entry) := es.filter fun e => !e.form.isField
def fields (es : List Entry) := es.filter fun e => e.form.isField

inductive Schedule : List Entry → List Entry → List Entry → Prop where
  | nil : Schedule [] [] []
  | field {e : Entry} : e.form.isField = true → Schedule es ms fs →
      Schedule (e::es) ms (e::fs)
  | method {e : Entry} : e.form.isField = false → Schedule es ms fs →
      Schedule (e::es) (e::ms) fs

theorem schedule (es : List Entry) : Schedule es (methods es) (fields es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    cases b : e.form.isField with
    | true =>
      simp only [methods,fields,List.filter_cons,b,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      exact .field b ih
    | false =>
      simp only [methods,fields,List.filter_cons,b,Bool.not_false,Bool.false_eq_true,↓reduceIte]
      exact .method b ih

def constructor (s : State) :=
  FunctionMetadata.constructor s ((Form.classValue false).code) (ascii "dummy")

structure Class where
  ctor : ObjectId
  proto : ObjectId
  state : State

def classValue (s : State) (es : List Entry) : Option Class := do
  let (i,j,t) ← constructor s
  let u ← install ⟨j,some i⟩ (methods es) t
  return ⟨i,j,u⟩

def ClassBuilt (s : State) (es : List Entry) (c : Class) :=
  Schedule es (methods es) (fields es) ∧
    ∃ t, constructor s = some (c.ctor,c.proto,t) ∧
      Entries ⟨c.proto,some c.ctor⟩ (methods es) t c.state

theorem class_built {s es c} (ok : classValue s es = some c) : ClassBuilt s es c := by
  obtain ⟨⟨i,j,t⟩,created,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,edits,r⟩ := Assign.bind_some_iff.mp r
  cases r
  exact ⟨schedule es,t,created,installed edits⟩

end JsProof.Test262.FunctionComputedName
