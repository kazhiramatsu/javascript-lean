import Test262TemplateCacheCaller

/-!
Direct eval uses the caller's global slots. The dynamic function body
reads the actual argument bindings of the new function. Its closure
allocates an ordinary function and prototype with a fresh parse site.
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

namespace Compilation

structure Context where
  tag : ObjectId
  global : Object
  world : State

def Context.finish (c : Context) (r : Capture) :=
  {c with global := r.after, world := r.call.world}

def engine : EvalResult.Engine Code Context where
  parse := fun s => do pure (.body false (← scriptText Read.tag s))
  eval := fun direct _ code c => do
    guard direct
    let r ← capture c.tag c.global c.world false compiled code
    pure (.normal .undef,c.finish r)

theorem direct (strict : Bool) (c : Context)
    (body : Next first (.direct s) code) (v : Coherent c.world)
    (ran : Captured c.tag c.global c.world false compiled code out) :
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text s)) c
      (.normal .undef) (c.finish out) := by
  cases body with
  | direct parsed _ =>
    exact .complete (body := code) (directive := false) (c := .normal .undef)
      rfl rfl (repack parsed rfl) (repack (permit rfl) (repack ((capture_iff v).mpr ran) rfl))

theorem disabled (strict : Bool) (c : Context) (s : Text) :
    EvalResult.perform engine false ⟨strict,true⟩ (.primitive (.text s)) c = none := rfl

def anonymous (w : State) := closure w "anonymous" 3

structure Recompiled (strict : Bool) (body : Code) (route : Later) (c : Context)
    (code : Code) (out : Capture) : Prop where
  source : Next body route code
  directEval : ∀ s, route = .direct s →
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text s)) c
      (.normal .undef) (c.finish out)
  constructed : ∀ s, route = .construct s →
    Parsed Read.returned s code ∧
    c.world.heap.node (anonymous c.world).1 = none ∧
    (anonymous c.world).2.heap.node (anonymous c.world).1 =
      some (FunctionNew.ordinaryFunction "anonymous" 3 c.world.heap.nodes.length) ∧
    Captured c.tag c.global (anonymous c.world).2 true compiled code out

theorem recompiles (strict : Bool) {p : Program} (c : Context)
    (codeOk : Next p.body p.later code) (v : Coherent c.world)
    (ran : Captured c.tag c.global (p.reenter c.world) p.later.usesFormals
      p.later.location code out) :
    Recompiled strict p.body p.later c code out := by
  refine ⟨codeOk,?_,?_⟩
  · intro s eq
    rw [eq] at codeOk
    rw [Program.reenter,eq] at ran
    exact direct strict c codeOk v ran
  · intro s eq
    rw [eq] at codeOk
    rw [Program.reenter,eq] at ran
    cases codeOk with
    | construct _ text =>
      have made := allocated c.world "anonymous" 3
      exact ⟨text,made.2.1,made.2.2,ran⟩

end Compilation

end JsProof.Test262.TemplateCache
