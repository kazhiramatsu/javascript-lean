import Test262TemplateTailStack

/-!
The inner ordinary functions resolve through a shared environment. Only the parameter named n and the ignored first argument vary. After the first transfer every GetTemplateObject is a cache hit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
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
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

/-- FunctionDeclarationInstantiation for the IIFE creates getF only in
the call-expression case. Both function objects close over the IIFE's
own bindings. They never close over the recursively replaced parameters. -/
def driver := closure TemplateValues.Template.start "" 0
def getter := closure driver.2 "getF" 0
def setup : Program → ObjectId × State
  | .member => closure driver.2 "f" 2
  | .factory => closure getter.2 "f" 2

def captured (p : Program) (finished : Bool) : FunctionReturn.Env :=
  let common := [("finished",GeneratorMeta.flag finished),("f",Objects.Value.object (setup p).1)]
  match p with
  | .member => common
  | .factory => ("getF",Objects.Value.object getter.1)::common

theorem functions (p : Program) :
    (setup p).2.heap.node (setup p).1 =
      some (FunctionNew.ordinaryFunction "f" 2 ((setup p).1-1)) ∧
    (setup p).2.heap.node driver.1 = some (FunctionNew.ordinaryFunction "" 0 5) ∧
    (p = .factory →
      (setup p).2.heap.node getter.1 = some (FunctionNew.ordinaryFunction "getF" 0 7) ∧
      getter.1 ≠ (setup p).1) := by
  cases p with
  | member => exact ⟨rfl,rfl,fun h => nomatch h⟩
  | factory => exact ⟨rfl,rfl,fun _ => ⟨rfl,by decide⟩⟩

structure Context where
  world : State
  stack : Stack
  function : V
  receiver : V
  bindings : FunctionReturn.Frame

def activate (p : Program) (world : State) (stack : Stack) (fn first : V) (n : Number) :
    Context :=
  ⟨world,stack,fn,.undef,
    FunctionReturn.enter true ["_","n"] [first,.primitive (.number n)] (captured p false)⟩

def current (p : Program) (w : State) (ks : Stack) (a : V) (n : Nat) :=
  activate p w (.f::ks) (.object (setup p).1) a (.ofNat n)

def getF (p : Program) : FunctionReturn.Frame :=
  FunctionReturn.enter true [] [] (captured p false)

def select (p : Program) (c : Context) : Option V := do
  match p with
  | .member => c.bindings.get "f"
  | .factory => do
    let v ← c.bindings.get "getF"
    guard (v = Objects.Value.object getter.1)
    (getF p).get "f"

theorem selected (p w ks a n) :
    select p (current p w ks a n) = some (.object (setup p).1) := by
  cases p <;> rfl

theorem closed (p w ks a n) :
    let c := current p w ks a n
    c.bindings.strict = true ∧ c.bindings.captured = captured p false ∧
    c.bindings.get "_" = some a ∧ c.bindings.get "n" = some (num n) ∧
    c.bindings.get "finished" = some (GeneratorMeta.flag false) ∧
    c.receiver = .undef ∧ c.function = .object (setup p).1 :=
  by cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem factory_return (w ks a n) :
    let c := current .factory w ks a n
    c.bindings.get "getF" = some (.object getter.1) ∧
    (getF .factory).strict = true ∧ (getF .factory).actual = [] ∧
    (getF .factory).captured = c.bindings.captured ∧
    (getF .factory).get "f" = some c.function ∧
    perform (stages .factory []) c.stack = some c.stack :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def site : Site := ⟨0,0,0⟩
def parts : Parts := [.empty,.empty]
def hot (p : Program) := (setup p).2.create site base parts

def Ready (p : Program) (w : State) : Prop :=
  w = (setup p).2 ∨ w = (hot p).2

theorem allocated_site (p : Program) :
    Request (setup p).2 site base parts (hot p).1 (hot p).2 := by
  cases p <;> exact .fresh (by intro h; cases h) (by decide) rfl rfl

theorem valid (p : Program) : (setup p).2.Valid := by
  cases p <;> exact (TemplateCache.empty _).valid

theorem reuse (ready : Ready p w) :
    request w site base parts = some (hot p) := by
  cases ready with
  | inl h => cases h; exact (request_iff (valid p)).mpr (allocated_site p)
  | inr h => cases h; exact (allocated_site p).repeat (valid p)

theorem once (p : Program) :
    Live (hot p).2.heap base (hot p).1 parts ∧
    request (hot p).2 site base parts = some (hot p) ∧
    (setup p).2.heap.node (hot p).1 = none ∧
    (setup p).2.heap.node ((hot p).1+1) = none := by
  have issued := allocated_site p
  exact ⟨issued.live (valid p),issued.repeat (valid p),
    issued.fresh_id (by cases p <;> rfl)⟩

end JsProof.Test262.TemplateTail
