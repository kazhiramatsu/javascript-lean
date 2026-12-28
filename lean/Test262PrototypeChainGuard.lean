import Test262PrototypeChainScope

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChain

def inherits : Item → Bool
  | .regular (.declare _ (some (.apply .create ..))) => true
  | _ => false

def observes : Item → Bool
  | .regular s => DescriptorScripts.observes s
  | _ => false

def safe (p : List Item) :=
  let ctx := p.flatMap names
  unique (ctx.map Prod.fst) && p.any inherits && p.all (allowed ctx)

theorem guarded {p} (ok : safe p = true) :
    let ctx := p.flatMap names
    unique (ctx.map Prod.fst) = true ∧ p.any inherits = true ∧ p.all (allowed ctx) = true := by
  simp only [safe,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

end JsProof.Test262.PrototypeChain
