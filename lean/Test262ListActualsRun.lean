import Test262ListActualsLoop

/-!
The arity of a call counts values. Reading the arguments object gives the size of the actual list, and a sparse array remains one ordinary object in its first slot. String accumulation checks every argument access in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ListActuals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Arrays (maxLength)
open DescriptorScripts (Store root)
open AnnexProperty (allowed permit)


inductive Expect where
  | length (n : Nat)
  | join (s : Text)
  deriving Lean.ToExpr

structure Program where
  arguments : List Argument
  expected : Expect
  deriving Lean.ToExpr

def returned (vs : List V) : Expect → Option Unit
  | .length n => guard (ObjectBox.strict (num vs.length) (num n))
  | .join s => do
    let out ← gather [] vs
    guard (out = s)

def run (strict : Bool) (p : Program) : Option Frame := do
  let (vs,h) ← actuals initial p.arguments
  guard (vs.length ≤ 65536)
  returned vs p.expected
  pure (enter strict h vs)

inductive Checked (f : Frame) (vs : List V) : Expect → Prop where
  | length : Read f lengthKey (num vs.length) → ObjectBox.strict (num vs.length) (num n) = true →
      Checked f vs (.length n)
  | join : gather [] vs = some s → Iteration f 0 [] vs.length s →
      Checked f vs (.join s)

def Runs (mode : Bool) (p : Program) (f : Frame) :=
  ∃ vs h, Actuals initial p.arguments (vs,h) ∧ vs.length ≤ 65536 ∧
    f = enter mode h vs ∧ Checked f vs p.expected

theorem returned_iff (small : vs.length ≤ 65536) :
    returned vs expected = some () ↔ Checked (enter mode h vs) vs expected := by
  cases expected with
  | length n =>
    constructor
    · exact fun ok => .length (length_read mode h vs) (allowed ok)
    · intro ok;cases ok with | length _ yes => exact permit yes
  | join s =>
    constructor
    · intro ok
      obtain ⟨out,hit,same⟩ := unpack ok
      rw [allowed same] at hit
      exact .join hit (loop mode h small hit)
    · intro ok
      cases ok with
      | join hit _ => exact repack hit (permit rfl)

theorem run_iff : run mode p = some f ↔ Runs mode p f := by
  constructor
  · intro ok
    obtain ⟨⟨vs,h⟩,args,ok⟩ := unpack ok
    obtain ⟨_,small,ok⟩ := unpack ok
    obtain ⟨⟨⟩,result,last⟩ := unpack ok
    cases last
    exact ⟨vs,h,actuals_iff.mp args,allowed small,rfl,(returned_iff (allowed small)).mp result⟩
  · rintro ⟨vs,h,args,small,rfl,ok⟩
    exact repack (actuals_iff.mpr args) (repack (permit small)
      (repack ((returned_iff small).mpr ok) rfl))

theorem Runs.length (ok : Runs mode p f) : Read f lengthKey (num p.arguments.length) := by
  obtain ⟨vs,h,args,_,rfl,_⟩ := ok
  rw [← args.count]
  exact length_read mode h vs

theorem Runs.ordered (ok : Runs mode ⟨xs,.join s⟩ f) : Iteration f 0 [] xs.length s := by
  obtain ⟨vs,h,args,_,_,checked⟩ := ok
  cases checked with
  | join _ steps =>
    have count : vs.length = xs.length := args.count
    rw [count] at steps
    exact steps

theorem Runs.array (ok : Runs mode ⟨[.holes n],e⟩ f) :
    Read f lengthKey (num 1) ∧
    ∃ i o, Read f (indexKey 0) (.object i) ∧ initial.node i = none ∧
      f.heap.node i = some o ∧ Objects.Arrays.lengthOf o = some (n,true) ∧
      ∀ k, k < maxLength → o.own (indexKey k) = none := by
  refine ⟨ok.length,?_⟩
  obtain ⟨vs,h,args,_,rfl,_⟩ := ok
  change Actuals initial [.holes n] (vs,h) at args
  cases args with
  | cons made rest =>
    cases rest
    obtain ⟨i,o,eq,fresh,hit,len,_,holes⟩ := sparse made
    cases eq
    exact ⟨i,o,index_read mode _ (show 1 ≤ maxLength by decide) (by decide) rfl,fresh,
      Objects.Heap.allocate_preserves hit _,len,holes⟩

end JsProof.Test262.ListActuals
