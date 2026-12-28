import Test262ReferenceDeleteRun
import Test262FunctionReturnFrame
import Test262TryFinallyCall
import Test262IfChoiceRule
import Test262StaticArrowRun

/-!
Missing arguments are initialized in an activation before evaluating the body. Explicit returns, normal fallthrough and false conditionals discharge separately. In the closed realms, the absent diagnostic function is never looked up.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceVoid
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open FunctionReturn (enter)
open StaticArrow (directive appendValue finishScript)

abbrev World := Objects.Heap Unit
abbrev Branch := TryFlow.Action World V

/-- The failure arm includes the diagnostic argument. It can be
arbitrary since successful comparisons must skip it entirely. -/
def branch (fail : Branch) (left right : V) : Branch :=
  TryFlow.condition .undef GeneratorMeta.truth
    (fun h => some (.ok (flag (!GeneratorMeta.strict left right)),h)) fail TryFlow.empty

def equal (fail : Branch) (a b : V) (h : World) : Option World := do
  let (.normal (some .undef),t) ← branch fail a b h | none
  pure t

theorem skipped {a b} (ok : GeneratorMeta.strict a b = true) (fail h) :
    branch fail a b h = some (.normal (some .undef),h) ∧ equal fail a b h = some h := by
  unfold equal branch
  rw [ok]
  exact ⟨rfl,rfl⟩

def discard (_ : V) : V := .undef

def typeOf : V → Option V
  | .primitive .undef => some (str "undefined")
  | _ => none

def voidChecks (fail : Branch) (strict : Bool) : Option World := do
  let (v,h) ← read "undefined" strict (start [])
  let h ← equal fail (← typeOf v) (str "undefined") h
  let h ← equal fail (← typeOf (discard (num 0))) (str "undefined") h
  let (v,h) ← read "undefined" strict h
  equal fail v (discard (num 0)) h

def install (h : World) (name : String) (arity : Nat) : World :=
  let proto := h.nodes.length
  let i := proto+1
  let (_,t) := h.allocate {ordinary with properties := [hidden "constructor" (.object i) true]}
  let (_,u) := t.allocate (fn 3 name arity [link proto true])
  match u.node 0 with
  | none => u
  | some g => u.setNode 0 (g.put (key name) (cell (.object i)))

def pair := install (install (start []) "test1" 1) "test2" 0
def single := install (start []) "test" 1

inductive Body where
  | identity | empty | checked

def Body.name : Body → String
  | .identity => "test1"
  | .empty => "test2"
  | .checked => "test"

def Body.id : Body → ObjectId
  | .identity | .checked => 5
  | .empty => 7

def Body.formals : Body → List String
  | .identity => ["x"]
  | .empty => []
  | .checked => ["arg"]

def Body.eval (b : Body) (strict : Bool) (fail : Branch)
    (args : List V) (h : World) : Option (TryFlow.Outcome World V) := do
  let f := enter strict b.formals args
  match b with
  | .identity => pure (.returned (← f.get "x"),h)
  | .empty => TryFlow.empty h
  | .checked => branch fail (← typeOf (← f.get "arg")) (str "undefined") h

def call (fail : Branch) (strict : Bool) (b : Body) (h : World) :
    Option (V × World) := do
  let (.object id,h) ← read b.name strict h | none
  guard (id = b.id)
  let (reply,t) ← b.eval strict fail [] h
  let .ok v ← TryFlow.discharge .undef reply | none
  pure (v,t)

def returns (fail : Branch) (strict : Bool) : Option World := do
  let (v,t) ← call fail strict .identity pair
  let t ← equal fail v (discard (num 0)) t
  let (w,t) ← call fail strict .empty t
  equal fail w (discard (num 0)) t

def missing (fail : Branch) (strict : Bool) : Option World := do
  let (.normal (.object i),h) ← ReferenceDelete.construct (start []) none | none
  let (.normal v,h) ← Objects.get (context "" strict).calls h i (key "newProperty")
    (.object i) h.nodes.length | none
  let (expected,h) ← read "undefined" strict h
  equal fail v expected h

theorem noActual (name : String) (strict : Bool) (outer : FunctionReturn.Env) :
    (enter strict [name] [] outer).get name = some .undef := by
  unfold FunctionReturn.Frame.get enter
  simp only [FunctionReturn.initializeNames,FunctionReturn.fetch,ite_true]
  rfl

theorem identity (fail strict h) (args : List V) :
    Body.identity.eval strict fail args h =
      some (.returned (args.head?.getD .undef),h) := by cases args <;> rfl

theorem body_results (fail strict h) :
    Body.identity.eval strict fail [] h = some (.returned .undef,h) ∧
    Body.empty.eval strict fail [] h = some (.normal none,h) ∧
    Body.checked.eval strict fail [] h = some (.normal (some .undef),h) :=
  ⟨rfl,rfl,rfl⟩

theorem called (fail strict) :
    call fail strict .identity pair = some (.undef,pair) ∧
      call fail strict .empty pair = some (.undef,pair) ∧
      call fail strict .checked single = some (.undef,single) :=
  by cases strict <;> exact ⟨rfl,rfl,rfl⟩

theorem fresh_read (strict : Bool) :
    let h := ((start []).allocate ordinary).2
    Objects.Get (context "" strict).calls h 4 (key "newProperty") (.object 4)
      h.nodes.length (.normal .undef,h) := Objects.get_iff.mpr rfl

end JsProof.Test262.ReferenceVoid
