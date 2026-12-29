import Test262ThisNest

/-!
The two assertions observe typeof(this) after Function.prototype.call has bound this. Each assertion receives its own argument expression and expected string. Calling through a direct function value retains its identity. An omitted thisArg and an explicitly undefined thisArg produce the same callee state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisCreated
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)
open Values (Text)
open ThisNest (Form Closure)

inductive Argument where
  | one | text | truth | undefinedValue | omitted | reference
  deriving Lean.ToExpr, DecidableEq

/-- Only the third function is observed as an object by the program.
The sibling callees use non-escaping call frames. -/
def prepare (declares : Bool) : Option V × Store :=
  if declares then
    let (c,h) := DescriptorScripts.closure initial .empty
    (match c with | .normal x => some x | _ => none,h)
  else (none,initial)

def argument (fn : Option V) : Argument → Option V
  | .one => some (num 1)
  | .text => some (str "1")
  | .truth => some (flag true)
  | .undefinedValue | .omitted => some .undef
  | .reference => fn

structure Check where
  force : Bool
  input : Argument
  wanted : Text
  deriving Lean.ToExpr

structure Trial where
  first : V
  last : V
  heap : Store

def inspect (strict : Bool) (fn : Option V) (h : Store) (p : Check) : Option (V × Store) := do
  let x ← argument fn p.input
  let (.normal v,t) ← dispatch (strict || p.force) h x .call | none
  if ascii (typeofValue t v) = p.wanted then some (v,t) else none

def Inspected (strict : Bool) (fn : Option V) (h : Store) (p : Check) (v : V) (t : Store) :=
  ∃ x, argument fn p.input = some x ∧ Frame (strict || p.force) h x v t ∧
    ascii (typeofValue t v) = p.wanted

theorem inspect_iff :
    inspect strict fn h p = some (v,t) ↔ Inspected strict fn h p v t := by
  constructor
  · intro ok
    obtain ⟨x,arg,ok⟩ := unpack ok
    obtain ⟨⟨c,u⟩,step,ok⟩ := unpack ok
    cases c with
    | typeError | throwValue => cases ok
    | normal w =>
      change (if ascii (typeofValue u w) = p.wanted then some (w,u) else none) = _ at ok
      split at ok
      next test => cases ok; exact ⟨x,arg,ThisForward.dispatch_iff.mp step,test⟩
      next => cases ok
  · rintro ⟨x,arg,step,test⟩
    refine repack arg (repack ((ThisForward.dispatch_iff (m := .call)).mpr step) ?_)
    exact ite_eq_left test

theorem omitted (strict fn h force wanted) :
    inspect strict fn h ⟨force,.omitted,wanted⟩ =
      inspect strict fn h ⟨force,.undefinedValue,wanted⟩ := rfl

theorem strict_receiver (ok : Inspected true fn h p v t) :
    argument fn p.input = some v ∧ t = h := by
  obtain ⟨x,arg,step,_⟩ := ok
  have same := step.unique (ThisForward.dispatch_iff.mp (ThisForward.literal .call h x))
  cases same
  exact ⟨arg,rfl⟩

theorem callable (strict force) :
    let (fn,h) := prepare true
    ∃ i, fn = some (.object i) ∧
      inspect strict fn h ⟨force,.reference,ascii "function"⟩ = some (.object i,h) := by
  exact ⟨22,rfl,inspect_iff.mpr ⟨.object 22,rfl,
    ThisForward.dispatch_iff.mp (ThisForward.object .call _ _ _),rfl⟩⟩

def pair (strict hasFn : Bool) (a b : Check) : Option Trial := do
  let (fn,h) := prepare hasFn
  let (x,t) ← inspect strict fn h a
  let (y,u) ← inspect strict fn t b
  pure ⟨x,y,u⟩

def Paired (strict hasFn : Bool) (a b : Check) (out : Trial) :=
  let (fn,h) := prepare hasFn
  ∃ t, Inspected strict fn h a out.first t ∧ Inspected strict fn t b out.last out.heap

theorem pair_iff : pair strict hasFn a b = some out ↔ Paired strict hasFn a b out := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,last,done⟩ := unpack ok
    cases done
    exact ⟨t,inspect_iff.mp first,inspect_iff.mp last⟩
  · rintro ⟨t,first,last⟩
    exact repack (inspect_iff.mpr first) (repack (inspect_iff.mpr last) rfl)

end JsProof.Test262.ThisCreated
