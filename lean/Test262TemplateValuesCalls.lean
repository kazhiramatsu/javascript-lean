import Test262TemplateValuesTags

/-!
The counter is a Script global. Each block resets it to zero before
evaluating its tagged call. The callback increments it before testing
arguments, then the caller reads the final value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

inductive Counter where
  | calls | callCount
  deriving Repr, Lean.ToExpr

namespace Counter
open VariableGlobal (global store value write)
open Template (State)
def name : Counter → String
  | .calls => "calls"
  | .callCount => "callCount"

def zero (c : Counter) := store c.name (num 0)
def one (c : Counter) := store c.name (num 1)
def reset (c : Counter) (before : Object) := write before (.name c.name) (num 0)

def increment (c : Counter) (before : Object) : Option (V × Object) := do
  let v ← value before (.name c.name)
  let updated ← ArrowBindings.arithmetic false v (num 1)
  pure (v,← write before (.name c.name) updated)

theorem once (c : Counter) :
    reset c (global c.name) = some c.zero ∧ reset c c.one = some c.zero ∧
    increment c c.zero = some (num 0,c.one) ∧
    value c.one (.name c.name) = some (num 1) ∧
    c.one.own (key c.name) = some (.data (num 1) true true false) := by
  refine ⟨(VariableGlobal.roundtrip c.name _).1,?_,?_,(VariableGlobal.roundtrip c.name _).2.2.2,
    Object.own_put ..⟩
  · cases c <;> rfl
  · have add : ArrowBindings.arithmetic false (num 0) (num 1) = some (num 1) := by decide +kernel
    refine repack (VariableGlobal.roundtrip c.name _).2.2.2 (repack add ?_)
    cases c <;> rfl

inductive Sequence (c : Counter) : Object → State → Nat → List Tag → Object → State → Prop where
  | done : Sequence c obj w n [] obj w
  | next : reset c before = some zeroed →
      Template.Request w (site n) Template.base tag.literal.parts i t →
      increment c zeroed = some (old,after) → Invoked w n tag i t →
      value after (.name c.name) = some (num 1) →
      Sequence c after t (n+1) tags last u →
      Sequence c before w n (tag::tags) last u

theorem Sequence.callsOnly {c before w n tags last u}
    (run : Sequence c before w n tags last u) : CallsAll w n tags u := by
  induction run with
  | done => exact .done
  | next _ _ _ invoked _ _ ih => exact .next invoked ih

theorem withCounter (c : Counter) {w n tags u} (run : CallsAll w n tags u)
    {before} (init : c.reset before = some c.zero) :
    Sequence c before w n tags (if tags.isEmpty then before else c.one) u := by
  induction run generalizing before with
  | done => exact .done
  | @next w n tag i t xs u invoked _ ih =>
    have step := ih (once c).2.1
    have tail : Sequence c c.one t (n+1) xs c.one u := by
      cases xs <;> exact step
    exact .next init invoked.issued (once c).2.2.1 invoked (once c).2.2.2.1 tail

theorem counted {c : Counter} {tags : List Tag} (someTag : tags ≠ []) :
    tags.all Tag.check = true ↔
      ∃ t, Sequence c (global c.name) Template.start 0 tags c.one t := by
  rw [all_iff ready]
  constructor
  · rintro ⟨u,run⟩
    have steps := withCounter c run (once c).1
    cases tags with
    | nil => exact False.elim (someTag rfl)
    | cons => exact ⟨_,steps⟩
  · rintro ⟨_,run⟩; exact ⟨_,run.callsOnly⟩

end Counter

end JsProof.Test262.TemplateValues
