import Test262EnumerateValuesRecordChange

/-! Object.values uses the actual internal-method dispatcher. Compare
each dense result element and its Array length with the expected
primitive array after the sequence of getter calls has finished. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateValuesRecord
open Objects Values DescriptorScripts

def agrees (o : Object) : Nat → List DescriptorScripts.Scalar → Bool
  | _,[] => true
  | i,c::cs =>
    match o.own (Assign.indexKey i),scalarValue c with
    | some (.data v true true true),some expected =>
      Test262.Properties.same v expected && agrees o (i+1) cs
    | _,_ => false

inductive Identical (o : Object) : Nat → List DescriptorScripts.Scalar → Prop where
  | done : Identical o i []
  | next : o.own (Assign.indexKey i) = some (.fresh v) → scalarValue c = some expected →
      Test262.Properties.same v expected = true → Identical o (i+1) cs → Identical o i (c::cs)

theorem identical {o i cs} (ok : agrees o i cs = true) : Identical o i cs := by
  induction cs generalizing i with
  | nil => exact .done
  | cons c cs ih =>
    rw [agrees] at ok
    split at ok
    · rename_i a b own value
      obtain ⟨same,next⟩ := Bool.and_eq_true_iff.mp ok
      exact .next own value same (ih next)
    · cases ok

def execute (b : Block) : Option Unit := do
  let h ← applyAll b.proxy initial b.changes
  let out ← Objects.Enumerate.run ops h (.enumerable .values) (.object (receiverId b.proxy))
  let .normal i := out.result | none
  let result ← out.heap.node i
  guard (decide (Arrays.lengthOf result = some (b.expected.length,true)))
  guard (agrees result 0 b.expected)
  return ()

def Complete (b : Block) : Prop :=
  ∃ h out i result, Changes b.proxy initial b.changes h ∧
    Objects.Enumerate.Enumerates ops h (.enumerable .values) (.object (receiverId b.proxy)) out ∧
    out.result = .normal i ∧ Objects.Enumerate.ResultArray ops out i ∧
    out.heap.node i = some result ∧ Arrays.lengthOf result = some (b.expected.length,true) ∧
    Identical result 0 b.expected

theorem complete {b} (ok : execute b = some ()) : Complete b := by
  unfold execute at ok
  obtain ⟨h,run,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,enum,rest⟩ := Assign.bind_some_iff.mp more
  cases observed : out.result with
  | normal i =>
    rw [observed] at rest
    obtain ⟨result,node,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨size,last⟩ := guard_then.mp last
    obtain ⟨equal,_⟩ := guard_then.mp last
    have made := Objects.Enumerate.run_iff.mp enum
    exact ⟨h,out,i,result,changed run,made,observed,made.array observed,node,
      of_decide_eq_true size,identical equal⟩
  | _ => rw [observed] at rest; cases rest

def check (p : Program) := p.all fun b => (execute b).isSome

def Verified (p : Program) : Prop := ∀ b ∈ p, Complete b

theorem verified {p} (ok : check p = true) : Verified p := by
  intro b mem
  unfold check at ok
  induction mem with
  | head =>
    rw [List.all_cons] at ok
    obtain ⟨pass,_⟩ := Bool.and_eq_true_iff.mp ok
    cases run : execute b with
    | none => rw [run] at pass; cases pass
    | some v => cases v; exact complete run
  | tail _ _ ih => rw [List.all_cons] at ok; exact ih (Bool.and_eq_true_iff.mp ok).2

end JsProof.Test262.EnumerateValuesRecord
