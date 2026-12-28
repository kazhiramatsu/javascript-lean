import Test262ArrowEnvironmentCall

/-!
Ordinary foo creates an arrow and returns it. The arrow is then called
outside the creating frame. Nested eval has a finite two-level grammar.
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

inductive Factory where
  | madeByEval (source : Text)
  | evalInside (source : Text)
  | writeGlobal (source : Text) (n : Nat)
  | objectScope (n : Nat)
  deriving Repr, Lean.ToExpr

def factory (w : World) (strict : Bool) : Factory → Option (V × World)
  | .madeByEval source => do
    let .body false .make ← decode source | none
    direct localStep 7 w strict source
  | .evalInside source => pure (w.create strict (.again source))
  | .writeGlobal source n => do
    let .body false (.assign actual) ← decode source | none
    guard (actual = n)
    let (_,t) ← direct localStep 7 w strict source
    pure (t.create strict (.name global))
  | .objectScope _ => do
    guard (strict = false)
    makeWith w

def factoryRealm (f : Factory) : World :=
  let vars := match f with
    | .writeGlobal .. => [variableSlot "a" .undef]
    | _ => []
  let props := match f with
    | .objectScope n => [(key "a",Descriptor.data (num n) true true true)]
    | _ => []
  let s := initial (variableSlot "foo" (.object 5) :: vars) props
  {scope := {s with heap := s.heap.setNode 5 (fn 6 "foo" 0)}}

/-- The function declaration in the outer Script captured the global
environment. A call from inside eval does not install the eval frame as
the function's outer environment. -/
def ordinary (w : World) (strict : Bool) : World :=
  {w with scope := ({w.scope with chain := w.scope.outer} : State).call 9 strict}

def twice (w : World) (strict : Bool) (f : Factory) : Option (V × World) := do
  let t ← w.readObject strict "foo" global (.object 5)
  let (arrow,r) ← factory (ordinary t strict) strict f
  let (.normal v,u) ← invoke (r.restore t.scope) arrow | none
  pure (v,u)

theorem ordinary_scope (w : World) (strict : Bool) :
    (ordinary w strict).scope.chain = .frame 9 :: w.scope.outer ∧
    (ordinary w strict).scope.receiver = EvalScopes.implicitThis strict ∧
    (ordinary w strict).scope.heap = w.scope.heap := ⟨rfl,rfl,rfl⟩

theorem twice_iff {w strict f v t} : twice w strict f = some (v,t) ↔
    ∃ caller arrow h, Reads w strict "foo" global (.object 5) caller ∧
      factory (ordinary caller strict) strict f = some (arrow,h) ∧
      invoke (h.restore caller.scope) arrow = some (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨c,called,ok⟩ := unpack ok
    obtain ⟨⟨arrow,h⟩,created,ok⟩ := unpack ok
    obtain ⟨⟨result,t⟩,ran,ok⟩ := unpack ok
    cases result with
    | normal _ => cases ok; exact ⟨_,_,_,readObject_iff.mp called,created,ran⟩
    | _ => cases ok
  · rintro ⟨caller,arrow,h,called,created,ran⟩
    exact repack (readObject_iff.mpr called) (repack created (repack ran rfl))

def callStep (source : Text) : Step
  | strict,.invoke,w => twice w strict (.evalInside source)
  | _,_,_ => none

theorem nested_iff {source outer w strict v t} :
    direct (callStep source) 7 w strict outer = some (v,t) ↔
      ∃ caller h, Reads w strict "eval" global evaluator caller ∧
        decode outer = some (.body false .invoke) ∧
        twice (entering caller .invoke 7) strict (.evalInside source) = some (v,h) ∧
        t = h.restore caller.scope := by
  rw [direct_step]
  constructor
  · rintro ⟨caller,code,h,called,parsed,stepped,restored⟩
    cases code with
    | invoke => exact ⟨caller,h,called,parsed,stepped,restored⟩
    | _ => cases stepped
  · rintro ⟨caller,h,called,parsed,stepped,restored⟩
    exact ⟨caller,.invoke,h,called,parsed,stepped,restored⟩

theorem write_captured {w strict source n v t}
    (ok : factory w strict (.writeGlobal source n) = some (v,t)) :
    ∃ observed h a, Reads w strict "eval" global evaluator observed ∧
      decode source = some (.body false (.assign n)) ∧
      WithEval.Assigned (context "a" strict) (.frame 7 :: observed.scope.chain)
        global (literal (num n)) observed.scope.heap (num n) h ∧
      t.latest = some a ∧ a.body = .name global ∧
      t.scope.heap = (h.allocate (Body.name global).node).2 := by
  obtain ⟨code,parsed,ok⟩ := unpack ok
  split at ok
  · obtain ⟨_,same,ran'⟩ := unpack ok
    obtain ⟨⟨x,u⟩,ran,created⟩ := unpack ran'
    cases allowed same
    obtain ⟨observed,c,h,read,dec,step,rfl⟩ := direct_step.mp ran
    cases Option.some.inj (parsed.symm.trans dec)
    obtain ⟨h,assignment,rfl⟩ := assignGlobal_iff.mp step
    have kept := assignment
    obtain ⟨_,_,_,e,_⟩ := assignment
    cases e
    cases created
    exact ⟨observed,h,_,read,parsed,kept,rfl,rfl,rfl⟩
  · cases ok

end JsProof.Test262.ArrowEnvironment
