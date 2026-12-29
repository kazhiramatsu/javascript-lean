import Test262EnumerateOrderMapBuild

/-! The checker only has to decide the source key order. The proof
constructs the descriptor-map and Reflect.ownKeys executions and the
fresh array whose indexed contents are the expected string/symbol list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateOrderMap
open Objects DescriptorScripts
open EnumerateOwn (factory ops)
open Objects.Enumerate (Created nameValue Enumerates)

def accepts (p : Block) :=
  (build p).any fun result => decide (result.1.ownKeys = p.expected) &&
    decide (p.expected.length ≤ Arrays.maxLength)

def Complete (p : Block) : Prop :=
  ∃ b h i t result out j, Built p b h ∧
    OwnDescriptors.Built root attributes h b i t ∧ t.node i = some result ∧
    result.ownKeys = b.ownKeys ∧
    Enumerates ops t .reflect (.object i) out ∧ out.result = .normal j ∧
    Created factory t (p.expected.map nameValue) j out.heap

theorem complete {p} (ok : accepts p = true) : Complete p := by
  unfold accepts at ok
  cases run : build p with
  | none => rw [run] at ok; cases ok
  | some answer =>
    obtain ⟨b,h⟩ := answer
    rw [run] at ok
    obtain ⟨same,fits⟩ := Bool.and_eq_true_iff.mp ok
    have bs := built run
    have size : p.expected.length ≤ Arrays.maxLength := of_decide_eq_true fits
    have order : b.ownKeys = p.expected := of_decide_eq_true same
    generalize eq : OwnDescriptors.run root attributes h b = pair
    obtain ⟨i,t⟩ := pair
    have made := OwnDescriptors.run_iff.mp eq
    obtain ⟨result,node,_,stable⟩ := made.order bs.unique
    have small : (p.expected.map nameValue).length ≤ Arrays.maxLength := by
      rw [List.length_map]; exact size
    obtain ⟨j,u,fresh⟩ := Objects.Enumerate.create_small factory t small
    let out : Objects.Enumerate.Trace State := ⟨.normal j,u,
      [.effect (.keys i (.normal p.expected)),.array (p.expected.map nameValue) j]⟩
    refine ⟨b,h,i,t,result,out,j,bs,made,node,stable,?_,rfl,Objects.Enumerate.created fresh⟩
    apply Objects.Enumerate.run_iff.mp
    unfold ops
    rw [Objects.Enumerate.reflect node,stable,order,Objects.Enumerate.observed,fresh]
    rfl

def check (p : Program) := p.all accepts

def Verified (p : Program) : Prop := ∀ q ∈ p, Complete q

theorem verified {p} (ok : check p = true) : Verified p := by
  intro q mem
  unfold check at ok
  induction mem with
  | head => rw [List.all_cons] at ok; exact complete (Bool.and_eq_true_iff.mp ok).1
  | tail _ _ ih => rw [List.all_cons] at ok; exact ih (Bool.and_eq_true_iff.mp ok).2

end JsProof.Test262.EnumerateOrderMap
