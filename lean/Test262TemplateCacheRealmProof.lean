import Test262TemplateCacheRealmRoute

/-!
The checker proves the original notSameValue assertion and additional separation facts for both site objects, their raw arrays, and their prototypes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheRealm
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
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

def execute (p : Program) : Option Unit := do
  let a ← invoke first home base p.body nilEnv
  let g ← setup a
  let l ← code p.source
  let b ← invoke (enter a.world) away 7 l nilEnv
  let _ ← test g a b
  pure ()

structure Flow (p : Program) (a : CallResult) (g : Object) (l : Code)
    (b : CallResult) (out : Object) : Prop where
  left : Called first home base p.body nilEnv a
  route : Routing a g
  parsed : code p.source = some l
  right : Called (enter a.world) away 7 l nilEnv b
  observation : Observed g a b out

theorem execute_iff :
    execute p = some () ↔ ∃ a g l b out, Flow p a g l b out := by
  constructor
  · intro ok
    obtain ⟨a,localCall,ok⟩ := unpack ok
    obtain ⟨g,route,ok⟩ := unpack ok
    obtain ⟨l,src,ok⟩ := unpack ok
    obtain ⟨b,remote,ok⟩ := unpack ok
    obtain ⟨u,seen,_⟩ := unpack ok
    have left := (invoke_iff ready).mp localCall
    have valid := ((advance left.issued).trans (entering _).1).coherent ready
    exact ⟨a,g,l,b,u,left,setup_iff.mp route,src,(invoke_iff valid).mp remote,test_iff.mp seen⟩
  · rintro ⟨a,g,l,b,u,left,route,src,remote,seen⟩
    have valid := ((advance left.issued).trans (entering _).1).coherent ready
    exact repack ((invoke_iff ready).mpr left) (repack (setup_iff.mpr route) (repack src
      (repack ((invoke_iff valid).mpr remote) (repack (test_iff.mpr seen) rfl))))

def Inherits (h : Store) (i k : ObjectId) :=
  ∃ o, h.node i = some o ∧ o.prototype = some k

theorem protos (present : Live h k i xs) : Inherits h i k ∧ Inherits h (i+1) k :=
  ⟨⟨_,present.template,rfl⟩,⟨_,present.spelling,rfl⟩⟩

structure Verified (strict : Bool) (p : Program) (a : CallResult) (g : Object)
    (l : Code) (b : CallResult) (out : Object) : Prop extends Flow p a g l b out where
  scanned : TemplateCache.Parsed Read.tag p.source l
  selected : a.world.heap.node 8 = some evalFn
  lookup : Objects.Get FunctionNew.deny a.world.heap 9 (key "eval") (.object 9)
    a.world.heap.nodes.length (.normal (.object 8),a.world.heap)
  eval : EvalResult.Performs engine true ⟨strict,false⟩ (input p.source) a.world
    (.normal (returned b)) b.world
  apart : Apart a.pointer b.pointer
  localSite : Live b.world.heap base a.pointer p.body.parts
  remoteSite : Live b.world.heap 7 b.pointer l.parts
  localArrays : Inherits b.world.heap a.pointer base ∧ Inherits b.world.heap (a.pointer+1) base
  remoteArrays : Inherits b.world.heap b.pointer 7 ∧ Inherits b.world.heap (b.pointer+1) 7

theorem Flow.verified (ok : Flow p a g l b out) (strict : Bool) :
    Verified strict p a g l b out := by
  obtain ⟨_,selected,lookup⟩ := imported ok.left ok.route
  have valid := ((advance ok.left.issued).trans (entering _).1).coherent ready
  obtain ⟨src,perform⟩ := evaluated strict ok.parsed ((invoke_iff valid).mpr ok.right)
  obtain ⟨apart,left,right⟩ := cross ok.left ok.right
  exact ⟨ok,src,selected,lookup,perform,apart,left,right,protos left,protos right⟩

def Effects (strict : Bool) (p : Program) := ∃ a g l b out, Verified strict p a g l b out

def check (p : Program) := (execute p).isSome

theorem check_iff (strict : Bool) : check p = true ↔ Effects strict p := by
  constructor
  · intro ok
    cases hit : execute p with
    | none => rw [check,hit] at ok; cases ok
    | some u =>
      cases u
      obtain ⟨a,g,l,b,out,flow⟩ := execute_iff.mp hit
      exact ⟨a,g,l,b,out,flow.verified strict⟩
  · rintro ⟨a,g,l,b,out,ok⟩
    rw [check,execute_iff.mpr ⟨a,g,l,b,out,ok.toFlow⟩]
    rfl

end JsProof.Test262.TemplateCacheRealm
