import Test262AnnexCatchSources
import Test262TryLoopTrace

/-!
The catch parameter is live before, during and after each loop. A classic loop has a checked finite derivation for its test, body, increment and exit. A computation beyond the admitted two tests is unsupported, never a successful empty loop. Outside the handler the outer var slot is observable again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCatch
open TryCatch (V World Action global fetch write enter assign realm catchAs)
open GeneratorMeta (num unpack repack)
open Values (Text)

inductive Kind where
  | keys
  | values (n : Nat)
  | counted (first limit increment : Text)
  deriving Lean.ToExpr

def counted (strict : Bool) (limit increment : Text) : TryLoop.Loop World V where
  test h := do pure (!GeneratorMeta.strict (← fetch strict "err" h) (stringValue limit))
  body h := do assign strict "during" (← fetch strict "err" h) h
  update := write strict "err" (stringValue increment)

def visitCounted (strict : Bool) (first limit increment : Text) (h : World) :
    Option World := do
  let s ← write strict "err" (stringValue first) h
  let (.normal _,t) ← (counted strict limit increment).run 2 true .undef s | none
  pure t

theorem count_iff {strict first limit increment h t} :
    visitCounted strict first limit increment h = some t ↔
    ∃ s n v, write strict "err" (stringValue first) h = some s ∧ n ≤ 2 ∧
      TryLoop.Trace (counted strict limit increment) n true .undef s (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨_,start,ok⟩ := unpack ok
    obtain ⟨⟨r,_⟩,ran,ok⟩ := unpack ok
    cases r <;> cases ok
    obtain ⟨_,enough,trace⟩ := TryLoop.run_iff.mp ran
    exact ⟨_,_,_,start,enough,trace⟩
  · rintro ⟨_,_,_,h,n,trace⟩
    exact repack h (repack (TryLoop.run_iff.mpr ⟨_,n,trace⟩) rfl)

def visit (strict : Bool) : Kind → World → Option World
  | .keys,h => do iteration strict (← enumerate) h
  | .values n,h => visitArray strict (num n) h
  | .counted a b c,h => visitCounted strict a b c h

def body (strict : Bool) (kind : Kind) : Action := fun s => do
  let t ← save strict "before" s
  let u ← visit strict kind t
  let v ← fetch strict "err" u
  assign strict "after" v u

def initial := realm [global "before" .undef,global "during" .undef,global "after" .undef,
  global "err" .undef] [] {}

def enterLoop (strict : Bool) (kind : Kind) (payload : V) :=
  TryCatch.accept (TryFlow.raise payload) (catchAs "err" (body strict kind)) initial

theorem entered {strict k old t} :
    enterLoop strict k old = some t ↔
    ∃ s u v w, save strict "before" (enter initial [("err",old)]) = some s ∧
      visit strict k s = some u ∧ fetch strict "err" u = some v ∧
      write strict "after" v u = some w ∧ t = enter w [] := by
  constructor
  · intro ok
    obtain ⟨_,run⟩ := TryCatch.accept_iff.mp ok
    obtain ⟨⟨r,z⟩,handler,closed⟩ := (TryFlow.caught_iff (x := old) (t := initial) rfl).mp run
    obtain ⟨w,ran,rfl⟩ := TryCatch.exit_iff.mp handler
    obtain ⟨_,before,ran⟩ := unpack ran
    obtain ⟨_,during,ran⟩ := unpack ran
    obtain ⟨_,read,ran⟩ := unpack ran
    obtain ⟨_,last,ran⟩ := unpack ran
    cases ran
    cases closed
    exact ⟨_,_,_,_,before,during,read,last,rfl⟩
  · rintro ⟨s,u,v,w,first,middle,read,last,rfl⟩
    exact TryCatch.accept_iff.mpr ⟨_,TryFlow.caught
      (e := .normal (some v)) rfl
      (TryCatch.exit_iff.mpr ⟨w,repack first (repack middle (repack read (repack last rfl))),rfl⟩)⟩

end JsProof.Test262.AnnexCatch
