import Test262AnnexClosureCapture

/-!
Mutable lexical and global cells have different owners. Assignment copies the old lexical value before mutation. The callee is resolved before the body, so overwriting initialBV in that same call does not invalidate the pending invocation. Return propagation uses the ordinary invocation rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexClosure
open AnnexEval (V)
open GeneratorMeta (key repack unpack)
open BlockAbrupt (follow)
open TryFlow (Action)

structure Cells where
  lexical : V
  initial : V
  current : V

def descriptor (name : String) (v : V) : Objects.Key × Objects.Descriptor :=
  (key name,.data v true true false)

def globals (s : Cells) : Objects.Object :=
  {properties := [descriptor "initialBV" s.initial,descriptor "currentBV" s.current]}

def firstWrite : Action Cells V := fun s =>
  some (.normal (some s.lexical),{s with initial := s.lexical})

def replace (v : V) : Action Cells V := fun s =>
  some (.normal (some v),{s with lexical := v})

def lastWrite : Action Cells V := fun s =>
  some (.normal (some s.lexical),{s with current := s.lexical})

theorem concrete_first (s : Cells) :
    AnnexEval.overwrite (globals s) "initialBV" s.lexical =
      some (globals {s with initial := s.lexical}) := rfl

theorem concrete_last (s : Cells) :
    AnnexEval.overwrite (globals s) "currentBV" s.lexical =
      some (globals {s with current := s.lexical}) := rfl

theorem binding_separate (s : Cells) (v) :
    globals {s with lexical := v} = globals s := rfl

def body (p : Closure) : Action Cells V :=
  follow firstWrite (follow (replace p.assigned) (follow lastWrite (ReturnFlow.leave p.output)))

def updated (p : Closure) (s : Cells) : Cells := ⟨p.assigned,s.lexical,p.assigned⟩

theorem body_post (p s) :
    body p s = some (.returned p.output,updated p s) := rfl

theorem invokes (p s) :
    ReturnFlow.Invocation .undef (body p) s (.ok p.output) (updated p s) :=
  ReturnFlow.returns (body_post p s) _

inductive Target where
  | original | initialBV | saved

def reference (p : Closure) (s : Cells) : Target → Option V
  | .original => AnnexEval.get p.realm p.home .f
  | .initialBV => AnnexEval.own (globals s) "initialBV"
  | .saved => permanent p

def environment (p : Closure) : Target → AnnexEval.State
  | .original => p.realm
  | .initialBV | .saved => recovered p

def call (p : Closure) (dest : Target) (s : Cells) : Option (V × Cells) := do
  let value ← reference p s dest
  guard (value = p.self)
  let (.ok out,t) ← ReturnFlow.invoke .undef (body p) s | none
  let literal ← AnnexEval.invoke (environment p dest) value
  guard (out = literal)
  pure (out,t)

structure Called (p : Closure) (dest : Target) (s : Cells) (out : V × Cells) : Prop where
  reference : AnnexClosure.reference p s dest = some p.self
  invocation : ReturnFlow.Invocation .undef (body p) s (.ok out.1) out.2
  code : AnnexEval.invoke (environment p dest) p.self = some out.1

theorem call_iff {p dest s out} : call p dest s = some out ↔ Called p dest s out := by
  constructor
  · intro ok
    obtain ⟨v,ref,ok⟩ := unpack ok
    obtain ⟨⟨⟩,g,ok⟩ := unpack ok
    have eq : v = p.self := ScopeEval.allowed g
    subst v
    obtain ⟨⟨r,t⟩,inv,ok⟩ := unpack ok
    cases r with
    | error => cases ok
    | ok v =>
      obtain ⟨u,found,ok⟩ := unpack ok
      obtain ⟨⟨⟩,h,eq⟩ := unpack ok
      have same : v = u := ScopeEval.allowed h
      subst u
      cases eq
      exact ⟨ref,ReturnFlow.invoke_iff.mp inv,found⟩
  · rintro ⟨a,b,c⟩
    refine repack a (repack (x := ()) ?_ (repack (ReturnFlow.invoke_iff.mpr b)
      (repack c (repack (x := ()) ?_ rfl))))
    all_goals unfold guard; rw [ite_eq_left rfl]; rfl

theorem call_post {p dest s} (ref : reference p s dest = some p.self) :
    call p dest s = some (p.output,updated p s) := by
  refine call_iff.mpr ⟨ref,invokes ..,?_⟩
  cases dest with
  | original => exact returnLiteral p
  | _ => exact survives p

end JsProof.Test262.AnnexClosure
