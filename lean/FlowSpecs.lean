import FlowShortRules
import FlowGlobalRules
import FlowCommaRules
import FlowChainWitness
import FlowBitValue
import FlowConversionRules
import FlowLooseMatch
import FlowNumeralRules
import FlowCoercionPlus
import FlowArrayBuilt
import FlowProfileCompose
import FlowGraph
import FlowCopy
import FlowInstall
import FlowCallable
import FlowDeletedFunction
import FlowLexicalFacts
import FlowMethodFacts
import FlowBindStatic
import FlowBindProfile
import FlowConstructionFields
import FlowHeritageDefault
import FlowPrivateCall
import FlowProxyInheritance
import FlowInstanceCycle
import FlowErrorIdentity
import FlowCoercionReference
import FlowCoercionArithmetic
import FlowObjectTagMatch
import FlowScreen
import FlowDepthRules
import FlowPolicyDecision
import FlowPartialGraph

/-! Convenience contracts for a single argument and an unchanged heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

def single {A : Type} (name : String) (encode : A → Val)
    (domain : A → Prop) (result : A → Reply) : Contract where
  name := name
  pre := fun _ _ args => ∃ a, args = [encode a] ∧ domain a
  post := fun h _ args out t =>
    t = h ∧ ∀ a, args = [encode a] → domain a → out = result a

def bigint (name : String) (domain : Int → Prop) (f : Int → Int) : Contract :=
  single name big domain (fun x => .ok (big (f x)))

theorem single_live {A : Type} {m : Module} {name encode domain result}
    {x : A} (valid : validValue (Module.initial m).heap (encode x)) (inDomain : domain x) :
    (single name encode domain result).live m := by
  refine Contract.witness (args := [encode x]) ?_ ⟨x,rfl,inDomain⟩
  intro v h
  cases List.mem_singleton.mp h
  exact valid

theorem bigint_live {m name domain f} {z : Int} (ok : domain z) :
    (bigint name domain f).live m :=
  single_live (x := z) trivial ok

theorem single_body {A : Type} {m : Module} {cs : Contracts} {fn : Decl}
    {name : String} {encode : A → Val} {domain : A → Prop} {result : A → Reply}
    (injective : ∀ a b, encode a = encode b → a = b)
    (run : ∀ h r x, domain x →
      wp (guarded m cs) (Act.finishCall (execList m fn.body))
        (fun o t => t.heap = h ∧ o = result x)
        ⟨h,[Env.params fn.params [encode x]],r⟩) :
    Body m cs fn (single name encode domain result) := by
  rintro h r args ⟨x,rfl,ok⟩
  apply (run h r x ok).consequence
  intro o t hit
  refine ⟨hit.1,?_⟩
  intro y same _
  cases injective x y (List.cons.inj same).1
  exact hit.2

theorem ranked_single {A : Type} {m : Module} {cs : Contracts} {rank : Measure}
    {fn : Decl} {name : String} {encode : A → Val} {domain : A → Prop} {result : A → Reply}
    (named : name = fn.name) (live : (single name encode domain result).live m)
    (injective : ∀ a b, encode a = encode b → a = b)
    (run : ∀ h r x, domain x → Smaller m cs rank (rank fn h r [encode x]) →
      wp (guarded m cs) (Act.finishCall (execList m fn.body))
        (fun o t => t.heap = h ∧ o = result x)
        ⟨h,[Env.params fn.params [encode x]],r⟩) :
    Ranked m cs rank fn (single name encode domain result) := by
  refine ⟨named,live,?_⟩
  rintro h r _ ⟨x,rfl,ok⟩ smaller
  apply (run h r x ok smaller).consequence
  intro o t hit
  refine ⟨hit.1,?_⟩
  intro y same _
  cases injective x y (List.cons.inj same).1
  exact hit.2

theorem bigint_body {m : Module} {cs : Contracts} {fn : Decl}
    {name : String} {domain : Int → Prop} {f : Int → Int}
    (run : ∀ h r x, domain x →
      wp (guarded m cs) (Act.finishCall (execList m fn.body))
        (fun o t => t.heap = h ∧ o = .ok (big (f x)))
        ⟨h,[Env.params fn.params [big x]],r⟩) :
    Body m cs fn (bigint name domain f) :=
  single_body (fun _ _ h => by cases h; rfl) run

theorem bigint_result {name : String} {domain : Int → Prop} {f : Int → Int}
    {h t : Heap} {r : Val} {x : Int} {out : Reply}
    (ok : domain x) (post : (bigint name domain f).post h r [big x] out t) :
    t = h ∧ out = .ok (big (f x)) :=
  ⟨post.1,post.2 x rfl ok⟩

end JsProof.Flow
