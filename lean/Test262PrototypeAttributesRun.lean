import Test262PrototypeAttributesBase

/-! Use the shared verifyProperty probes at the exact receiver and
key. A successful configurable probe may delete the property, so keep
the descriptor snapshot distinct from the final heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeAttributes
open Objects
open DescriptorScripts (Store V)

def run (c : Code) : Option Store := do
  let (.normal (.object i),h) ← PrototypeChange.snapshot origin | none
  guard (c.checks.all (row h i))
  let receiver ← c.target.select h i
  let (.normal (.object j),t) ← DescriptorScripts.eval h c.fields | none
  let o ← t.node receiver
  let d ← o.own c.target.key
  let desc ← t.node j
  let final ← DescriptorScripts.verifyPresent t receiver c.target.key d desc false
  guard (!final.extra.invalid)
  return final

def Verified (c : Code) (final : Store) : Prop :=
  ∃ i h receiver j t o d desc,
    PrototypeChange.snapshot origin = some (.normal (.object i),h) ∧
    (∀ cmd ∈ c.checks, Observed h i cmd) ∧ c.target.select h i = some receiver ∧
    DescriptorScripts.eval h c.fields = some (.normal (.object j),t) ∧
    t.node receiver = some o ∧ o.own c.target.key = some d ∧ t.node j = some desc ∧
    DescriptorScripts.verifyPresent t receiver c.target.key d desc false = some final ∧
    final.extra.invalid = false

theorem verified (ok : run c = some final) : Verified c final := by
  unfold run at ok
  obtain ⟨⟨result,h⟩,begun,ok⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨rows,ok⟩ := DescriptorScripts.guard_then.mp ok
      obtain ⟨receiver,which,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨fields,t⟩,built,ok⟩ := Assign.bind_some_iff.mp ok
      cases fields with
      | typeError | throwValue => cases ok
      | normal x =>
        cases x with
        | primitive | symbol => cases ok
        | object j =>
          obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨d,own,ok⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨desc,attrs,ok⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨u,checked,ok⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨good,done⟩ := DescriptorScripts.guard_then.mp ok
          cases done
          exact ⟨i,h,receiver,j,t,o,d,desc,begun,fun _ m => observations rows m,
            which,built,node,own,attrs,checked,(Bool.not_eq_true' _).mp good⟩

end JsProof.Test262.PrototypeAttributes
