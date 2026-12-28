import Test262ArrowEnvironmentFactory

/-!
Script declarations and function-local var bindings. For the throwing
callback the caller is restored even when evaluating the body failed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowEnvironment
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn hidden)
open EvalScopes (State Record Chain Memory Store variableSlot initial globalThis withScope
  withObject evaluator global context lookupValue lookupValue_iff Resolved)
open Objects.Compound
open EvalResult (Engine Site perform)

def install (w : World) (strict : Bool) (name : String) (owner : Record) (b : Body) :
    Option World := do
  let h ← WithEval.claim (context name strict) w.scope.chain owner w.scope.heap
  let (v,t) := (w.move h).create strict b
  let (.normal (),u) ← Env.write (context name strict) t.scope.heap owner v | none
  pure (t.move u)

theorem installed {w strict name owner b u}
    (ok : install w strict name owner b = some u) :
    ∃ h v t, Env.Resolves (context name strict) w.scope.heap w.scope.chain (.normal (some owner),h) ∧
      (w.move h).create strict b = (v,t) ∧
      Env.write (context name strict) t.scope.heap owner v = some (.normal (),u.scope.heap) ∧
      u.latest = t.latest := by
  obtain ⟨h,claim,ok⟩ := unpack ok
  cases allocated : (w.move h).create strict b with
  | mk v t =>
    change (match (w.move h).create strict b with
      | (x,s) => do
        let (.normal (),u) ← Env.write (context name strict) s.scope.heap owner x | none
        pure (s.move u)) = some u at ok
    rw [allocated] at ok
    obtain ⟨⟨c,k⟩,written,ok⟩ := unpack ok
    cases c with
    | normal z => cases z; cases ok; exact ⟨h,v,t,WithEval.claim_iff.mp claim,allocated,written,rfl⟩
    | _ => cases ok

def callNamed (w : World) (strict : Bool) (name : String) (owner : Record) :
    Option (Objects.Completion V × World) := do
  let (callee,t) ← w.read strict name owner
  invoke t callee

def callback (strict : Bool) (n : Nat) :=
  let s := initial (if strict then [] else [variableSlot "af" .undef]) []
  let w : World := {scope := if strict then (s.call 11 true).bind 11 "af" .undef else s}
  let owner : Record := if strict then .frame 11 else global
  (s,w,owner,Body.writeFoo n)

def runWrite (strict : Bool) (n : Nat) : Option (Objects.Completion V × World) := do
  let (caller,w,owner,b) := callback strict n
  let t ← install w strict "af" owner b
  let (result,u) ← callNamed t strict "af" owner
  pure (result,u.restore caller)

def sloppy (n : Nat) : Option (V × World) := do
  let (.normal .undef,t) ← runWrite false n | none
  let (v,u) ← t.read false "foo" global
  guard (u.scope.slot "foo" = some (.data v true true true))
  pure (v,u)

/-- Only a missing reference can reach this typeof branch. -/
def missingTypeof (w : World) : Option (V × World) := do
  let (.normal none,t) ← Env.resolve (unresolved true) w.scope.heap w.scope.chain | none
  pure (str "undefined",w.move t)

def caught (n : Nat) : Option (V × World) := do
  let (.throwValue (.object i),w) ← runWrite true n | none
  guard (w.scope.heap.node i = some errorObject)
  missingTypeof w

theorem checked_throw {n v u} (ok : caught n = some (v,u)) :
    ∃ i w t, runWrite true n = some (.throwValue (.object i),w) ∧
      w.scope.heap.node i = some errorObject ∧
      Env.Resolves (unresolved true) w.scope.heap w.scope.chain (.normal none,t) ∧
      v = str "undefined" ∧ u = w.move t := by
  obtain ⟨⟨c,w⟩,ran,ok⟩ := unpack ok
  split at ok
  · rename_i i a route
    cases route
    obtain ⟨_,isError,ok⟩ := unpack ok
    obtain ⟨⟨r,t⟩,found,ok⟩ := unpack ok
    split at ok
    · rename_i u hit
      cases hit
      cases ok; exact ⟨_,_,_,ran,allowed isError,Env.resolve_iff.mp found,rfl,rfl⟩
    · cases ok
  · cases ok

theorem created_global {n v u} (ok : sloppy n = some (v,u)) :
    ∃ w, runWrite false n = some (.normal .undef,w) ∧
      Reads w false "foo" global v u ∧ u.scope.slot "foo" = some (.data v true true true) := by
  obtain ⟨⟨c,w⟩,ran,ok⟩ := unpack ok
  split at ok
  · rename_i u route
    cases route
    obtain ⟨⟨x,t⟩,look,ok⟩ := unpack ok
    obtain ⟨_,slot,ok⟩ := unpack ok
    cases ok
    exact ⟨_,ran,reads_iff.mp look,allowed slot⟩
  · cases ok

def parameter (n : Nat) : Option (V × World) := do
  let w : World := {scope := initial [variableSlot "yield" .undef,variableSlot "f" .undef,variableSlot "paramValue" .undef] []}
  let (_,s) ← assignGlobal w false "yield" (literal (num n))
  let t ← install s false "f" global .parameter
  let (.normal .undef,u) ← callNamed t false "f" global | none
  u.read false "paramValue" global

end JsProof.Test262.ArrowEnvironment
