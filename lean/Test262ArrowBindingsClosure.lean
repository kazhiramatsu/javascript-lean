import Test262ArrowBindingsBody

/-!
ECMA-262 (2025) §§10.2 and 15.3. NamedEvaluation and immediate
invocation allocate a fresh ordinary function object. An arrow preserves
the surrounding environment, has no own this binding, and is nonconstructible.
The global record is kept separately from the heap of locally created objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

structure Definition where
  params : Params
  body : Body
  deriving Repr, Lean.ToExpr

structure Closure where
  pointer : ObjectId
  code : Definition
  outer : Env

def Definition.node (d : Definition) (name : String) : Object :=
  GeneratorMeta.fn 1 name d.params.arity

def create (h : Store) (d : Definition) (name : String) (outer : Env) : Closure × Store :=
  let (i,t) := h.allocate (d.node name)
  (⟨i,d,outer⟩,t)

/-- The name and expected argument count are the only own properties. -/
theorem metadata (d : Definition) (name : String) :
    (d.node name).prototype = some 1 ∧ (d.node name).extensible = true ∧
    (d.node name).own (key "name") = some (.data (str name) false false true) ∧
    (d.node name).own (key "length") = some (.data (num d.params.arity) false false true) ∧
    (d.node name).own (key "prototype") = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem allocated (h d name outer) :
    let (c,t) := create h d name outer
    h.node c.pointer = none ∧ t.node c.pointer = some (d.node name) ∧
      c.outer = outer ∧ c.code = d := by
  exact ⟨h.allocate_fresh (d.node name),h.node_allocate _,rfl,rfl⟩

structure Installed where
  closure : Closure
  global : Object
  heap : Store

def install (h : Store) (name : String) (d : Definition) : Option Installed := do
  let (c,t) := create h d name []
  let g ← VariableGlobal.write (VariableGlobal.global name) (.name name) (.object c.pointer)
  pure ⟨c,g,t⟩

def declared (h : Store) (name : String) (d : Definition) : Installed :=
  let (c,t) := create h d name []
  ⟨c,VariableGlobal.store name (.object c.pointer),t⟩

theorem installed (h name d) : install h name d = some (declared h name d) :=
  repack (VariableGlobal.roundtrip name (.object (create h d name []).1.pointer)).1 rfl

theorem published {h name d w} (ok : install h name d = some w) :
    w.closure.code = d ∧ w.closure.outer = [] ∧ h.node w.closure.pointer = none ∧
    w.heap.node w.closure.pointer = some (d.node name) ∧
    w.global.own (key name) = some (.data (.object w.closure.pointer) true true false) ∧
    VariableGlobal.value w.global (.name name) = some (.object w.closure.pointer) ∧
    VariableGlobal.value w.global (.field (ascii name)) = some (.object w.closure.pointer) := by
  cases Option.some.inj ((installed h name d).symm.trans ok)
  exact ⟨rfl,rfl,h.allocate_fresh (d.node name),h.node_allocate (d.node name),
    VariableGlobal.descriptor_after name _,VariableGlobal.reads name _⟩

/-- This model contains [[Call]] only, with lexical this. The host receiver
does not affect arrow bindings. No [[Construct]] or prototype is installed. -/
def Closure.invoke (c : Closure) (h : Store) (_receiver : V) (args : List V) :
    Option (V × Store) := do
  let (env,t) ← c.code.params.bind h args
  c.code.body.run ⟨env,c.outer⟩ t

theorem lexical (c : Closure) (h r s args) : c.invoke h r args = c.invoke h s args := rfl

inductive Completes (s : Scope) (t : Store) : Body → V → Store → Prop where
  | concise : Evaluates s t e v u → Completes s t (.concise e) v u
  | give : Evaluates s t e v u → Completes s t (.give e) v u
  | discard : Evaluates s t e v u → Completes s t (.discard e) .undef u
  | empty : Completes s t .empty .undef t

theorem completes_iff {s t b v u} :
    Body.run s t b = some (v,u) ↔ Completes s t b v u := by
  constructor
  · intro ok
    cases b with
    | concise _ => exact .concise (eval_iff.mp ok)
    | give _ => exact .give (eval_iff.mp ok)
    | discard _ =>
      obtain ⟨rfl,_,done⟩ := discard_iff.mp ok
      exact .discard done
    | empty => cases Option.some.inj ok; exact .empty
  · intro step
    cases step with
    | concise ev | give ev => exact eval_iff.mpr ev
    | discard ev => exact discard_iff.mpr ⟨rfl,_,ev⟩
    | empty => rfl

structure Called (c : Closure) (h : Store) (args : List V) (v : V) (u : Store) : Prop where
  entered : ∃ locals t, c.code.params.bind h args = some (locals,t) ∧
    Completes ⟨locals,c.outer⟩ t c.code.body v u

theorem called_iff {c : Closure} {h r args v u} :
    c.invoke h r args = some (v,u) ↔ Called c h args v u := by
  constructor
  · intro ok
    obtain ⟨⟨locals,t⟩,entered,run⟩ := unpack ok
    exact ⟨locals,t,entered,completes_iff.mp run⟩
  · rintro ⟨locals,t,entered,done⟩
    exact repack entered (completes_iff.mpr done)

theorem Called.unique {c h args x y u v}
    (a : Called c h args x u) (b : Called c h args y v) : (x,u) = (y,v) :=
  Option.some.inj (((called_iff (r := .undef)).mpr a).symm.trans
    ((called_iff (r := .undef)).mpr b))

end JsProof.Test262.ArrowBindings
