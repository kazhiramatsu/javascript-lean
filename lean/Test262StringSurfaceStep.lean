import Test262StringSurfaceCheck

/-! The holder is obtained anew for each action. Function.prototype
has identity 34. Only fresh property names can be added to it.
Conversion methods can be replaced without touching [[StringData]]. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.StringSurface
open Objects
open Values (Datum Text Number)
open StringScripts (World getter)
open StringCalls (remember)
open StringMutation (Source reference)

inductive Test where
  | inspect (key : Key) (p : Probe)
  | compare (key : Key) (same : Bool) (d : Datum)
  | parent
  | install (key : Key) (body : Text)
  | text (s : Text)
  deriving Lean.ToExpr

def matchesValue (same : Bool) (x y : Datum) :=
  if same then Harness.same x y else Harness.strict x y

def inspectAt (h : World) (i : ObjectId) : Test → Option World
  | .inspect k p => inspect h i k p
  | .compare k same d => do
    let (.primitive actual,t) ← StringMutation.read h i k | none
    guard (matchesValue same actual d)
    return t
  | .parent => do
    guard (← Lineage.contains h i 34)
    return h
  | .install k s => do
    let (v,t) ← closure s h
    Strings.Member.write getter t i k v .assignment
  | .text s => StringCreation.observe h (.object i) (.compareText false true s)

inductive Satisfied (h : World) (i : ObjectId) : Test → World → Prop where
  | inspect : Passed h i k p t → Satisfied h i (.inspect k p) t
  | compare : Get getter h i k (.object i) 3 (.normal (.primitive actual),t) →
      matchesValue same actual d = true → Satisfied h i (.compare k same d) t
  | parent : Reach h i 34 → Lineage.isPrototypeOf StringCreation.boxes h
      (.object 34) (.object i) = some (.normal true,h) → Satisfied h i .parent h
  | install : closure s h = some (v,t) → Set getter t i k v (.object i) 3 (.normal true,u) →
      Satisfied h i (.install k s) u
  | text : Conversion.Exotic.Converts StringCreation.realm.ops.conversion
      StringCreation.realm.ops.toPrimitive h none (.object i) (.normal raw,t) →
      StringCreation.strictText s raw = true → Satisfied h i (.text s) t

theorem satisfied (ok : inspectAt h i x = some t) : Satisfied h i x t := by
  cases x with
  | inspect => exact .inspect (inspected ok)
  | compare k same d =>
    obtain ⟨⟨v,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object | symbol => cases rest
    | primitive actual =>
      dsimp only at rest
      cases eq : matchesValue same actual d <;> rw [eq] at rest <;> cases rest
      exact .compare (StringMutation.read_iff.mp first) eq
  | parent =>
    obtain ⟨b,path,rest⟩ := Assign.bind_some_iff.mp ok
    cases b <;> cases rest
    have call := Lineage.object_test StringCreation.boxes path
    exact .parent (call.2.mp rfl) call.1
  | install k s =>
    obtain ⟨⟨c,w⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | throwValue | typeError => cases rest
    | normal b =>
      cases b <;> cases rest
      exact .install rfl (set_iff.mpr made)
  | text =>
    obtain ⟨_,convert,answer⟩ := StringCreation.loose_conversion ok
    exact .text convert answer

inductive Action where
  | build (name : String) (input : StringCreation.Argument)
  | save (name : String)
  | identity (name : String)
  | add (key : Key) (value : Datum)
  | test (base : Source) (x : Test)
  deriving Lean.ToExpr

def Action.helper : Action → Bool
  | .test _ (.inspect _ p) => p.helper
  | _ => false

def Action.observation : Action → Bool
  | .test _ (.install ..) => false
  | .test .. | .identity .. => true
  | _ => false

def step (h : World) : Action → Option World
  | .build n a => do
    let (.normal v,t) ← StringCreation.invoke h ⟨true,a⟩ | none
    return remember n v t
  | .save n => do
    let (v,t) ← reference h .prototype
    return remember n v t
  | .identity n => do
    let (.object i,t) ← reference h .prototype | none
    guard (t.extra.read n = some (.object i))
    return t
  | .add k d => Strings.Member.write getter h 34 k (.primitive d) .assignment
  | .test base x => do
    let (.object i,t) ← reference h base | none
    inspectAt t i x

inductive Step (h : World) : Action → World → Prop where
  | build : StringCreation.Invoked h ⟨true,a⟩ (.normal v,t) →
      Step h (.build n a) (remember n v t)
  | save : reference h .prototype = some (v,t) → Step h (.save n) (remember n v t)
  | identity : reference h .prototype = some (.object i,t) →
      t.extra.read n = some (.object i) → Step h (.identity n) t
  | add : Set getter h 34 k (.primitive d) (.object 34) 3 (.normal true,t) → Step h (.add k d) t
  | test : reference h base = some (.object i,t) → Satisfied t i x u → Step h (.test base x) u

theorem stepped (ok : step h a = some t) : Step h a t := by
  cases a with
  | build =>
    obtain ⟨⟨v,u⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases v <;> cases last
    exact .build (StringCreation.invoke_iff.mp hit)
  | save =>
    obtain ⟨⟨v,u⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .save hit
  | identity name =>
    obtain ⟨⟨v,u⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive | symbol => cases last
    | object i =>
      by_cases eq : u.extra.read name = some (.object i)
      · simp only [guard,eq,ite_true] at last
        cases last
        exact .identity hit eq
      · simp only [guard,eq,ite_false] at last
        cases last
  | add k d =>
    change Strings.Member.write getter h 34 k (.primitive d) .assignment = _ at ok
    cases Strings.Member.write_iff.mp ok with
    | assignment set => exact .add set
  | test =>
    obtain ⟨⟨v,u⟩,hit,last⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive | symbol => cases last
    | object i => exact .test hit (satisfied last)

end JsProof.Test262.StringSurface
