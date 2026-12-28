import Test262TemplateCacheSite

/-!
Allocate the ordinary tag and any factory or named runner. Global data
slots are disjoint from template arrays. Each tag call writes the first
actual argument into the same captured global binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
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
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open Invoke (Code Env Arg closure allocated invoke Called invoke_iff)

def global (g : Object) (x : String) := VariableGlobal.value g (.name x)
def assign (g : Object) (x : String) (v : V) := VariableGlobal.write g (.name x) v

def Globals.names : Globals → List String
  | .none => []
  | .one => ["a"]
  | .two => ["a","b"]

def Globals.run (g : Object) : Globals → Option Object
  | .none => some g
  | .one => assign g "a" (num 1)
  | .two => do assign (← assign g "a" (num 1)) "b" (num 2)

def Caller.binding : Caller → Option String
  | .script => none
  | .named => some "runTemplate"
  | .factory => some "factory"

def declarations (p : Program) : Object :=
  let names := match p.globals with
    | .none => ["previousObject","firstObject"]
    | _ => p.globals.names ++ ["firstObject","previousObject"]
  let functions := match p.caller.binding with
    | none => ["tag"]
    | some name => ["tag",name]
  VariableHoist.allocate false ((functions ++ names).map key)

def nulls (g : Object) (vars : Globals) := do
  let t ← vars.run g
  let (x,y) := match vars with
    | .none => ("previousObject","firstObject")
    | _ => ("firstObject","previousObject")
  assign (← assign t x (.primitive .null)) y (.primitive .null)

structure Start where
  tag : ObjectId
  heap : Store
  global : Object

def prepare (p : Program) : Option Start := do
  let (id,h) := FunctionNew.ordinary ArrowBindings.initial "tag" 1
  let g ← assign (declarations p) "tag" (.object id)
  let (v,t) ← match p.caller.binding with
    | none => pure (h,g)
    | some name => do
      let (f,u) := FunctionNew.ordinary h name 0
      let t ← assign g name (.object f)
      guard (global t name = some (Objects.Value.object f))
      pure (u,t)
  pure ⟨id,v,← nulls t p.globals⟩

def activate (caller : Caller) (w : State) : State :=
  match caller with
  | .factory => (closure w "" 0).2
  | _ => w

theorem activate_preserves (c : Caller) (w : State) : Advance w (activate c w) := by
  cases c with
  | factory => exact (allocated w "" 0).1
  | _ => exact .refl w

def Start.enter (s : Start) (caller : Caller) := activate caller ⟨s.heap,[]⟩

theorem Start.coherent (s : Start) (c : Caller) : Coherent (s.enter c) :=
  (activate_preserves _ _).coherent (empty s.heap)

def Program.reenter (p : Program) (w : State) : State :=
  match p.later with
  | .same => activate p.caller w
  | .construct _ => (closure w "anonymous" 3).2
  | _ => w

theorem Program.advance (p : Program) (w : State) : Advance w (p.reenter w) := by
  unfold reenter
  cases p.later with
  | same => exact activate_preserves _ _
  | construct => exact (allocated w "anonymous" 3).1
  | _ => exact .refl _

def Later.usesFormals : Later → Bool
  | .construct _ => true
  | _ => false

def environment (localArgs : Bool) (g : Object) (id : ObjectId) : Env :=
  if localArgs then dynamicEnv (.object id) else global g

structure Capture where
  call : Invoke.Result
  after : Object

/-- Resolve the original tag. The returned closure in the factory
case uses the same global environment as the source declaration. -/
def capture (tag : ObjectId) (g : Object) (w : State) (localArgs : Bool)
    (k : Site) (l : Code) : Option Capture := do
  guard (global g "tag" = some (Objects.Value.object tag))
  let result ← invoke w k base l (environment localArgs g tag)
  let after ← assign g "previousObject" (.object result.pointer)
  guard (global after "previousObject" = some (Objects.Value.object result.pointer))
  pure ⟨result,after⟩

structure Captured (tag : ObjectId) (g : Object) (w : State) (localArgs : Bool)
    (k : Site) (l : Code) (out : Capture) : Prop where
  resolved : global g "tag" = some (.object tag)
  invoked : Called w k base l (environment localArgs g tag) out.call
  wrote : assign g "previousObject" (.object out.call.pointer) = some out.after
  reads : global out.after "previousObject" = some (.object out.call.pointer)

theorem capture_iff {id : ObjectId} (v : Coherent w) :
    capture id g w localArgs k l = some out ↔ Captured id g w localArgs k l out := by
  constructor
  · intro ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    obtain ⟨_,hit,ok⟩ := unpack ok
    obtain ⟨_,written,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    cases ok
    exact ⟨allowed seen,(invoke_iff v).mp hit,written,allowed read⟩
  · intro ok
    exact repack (permit ok.resolved) (repack ((invoke_iff v).mpr ok.invoked)
      (repack ok.wrote (repack (permit ok.reads) rfl)))

theorem Captured.called {id : ObjectId} (ok : Captured id g w localArgs k l out) :
    environment localArgs g id "tag" = some (.object id) ∧
    out.call.actual.head? = global out.after "previousObject" := by
  refine ⟨?_,ok.reads.symm⟩
  cases localArgs with
  | false => exact ok.resolved
  | true => rfl

end JsProof.Test262.TemplateCache
