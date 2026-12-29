import Test262PrototypeObservationScope

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeObservation

def defines : Item → Bool
  | .regular (.act (.evaluate (.apply (.define _) ..))) => true
  | _ => false

def observes : Item → Bool
  | .regular s => DescriptorScripts.observes s
  | _ => false

def safe (p : List Item) :=
  let ctx := p.flatMap names
  let locals := ctx.map Prod.fst
  DescriptorReceiver.unique locals && !locals.contains math && !locals.contains json &&
    p.any defines && p.all (allowed ctx)

-- A local named verifyEnumerable must not replace a helper in scope.
def collisionFree (helper : Bool) (p : List Item) :=
  !(helper && ((p.flatMap names).map Prod.fst).contains flag)

theorem helper_disjoint {p}
    (required : collisionFree true p = true) :
    ((p.flatMap names).map Prod.fst).contains flag = false := by
  simp only [collisionFree,Bool.true_and,Bool.not_eq_true'] at required
  exact required

theorem guarded {p} (ok : safe p = true) :
    let ctx := p.flatMap names
    let locals := ctx.map Prod.fst
    DescriptorReceiver.unique locals = true ∧ locals.contains math = false ∧
    locals.contains json = false ∧ p.any defines = true ∧ p.all (allowed ctx) = true := by
  simp only [safe,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

end JsProof.Test262.PrototypeObservation
