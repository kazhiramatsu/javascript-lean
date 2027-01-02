import JModelProxyDelegateEntry

/-! Successful observations read length and each indexed property
on the very heap produced by the constructor or the generator drain. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
variable {xs : List V} {n k : Nat}

def Cells (h : Memory) (i : ObjectId) (start : Nat) : Nat → List V → Prop
  | 0,xs => xs = []
  | k+1,xs => ∃ v vs, xs = v :: vs ∧ Runs machine (get i (indexKey start)) h v h ∧
      Cells h i (start+1) k vs

theorem cells : Cells h i n k xs ↔ elements h i n k = some xs := by
  induction k generalizing n xs with
  | zero =>
    rw [Cells,elements,Option.some.injEq]
    exact eq_comm
  | succ k ih =>
    rw [Cells,elements]
    constructor
    · rintro ⟨v,vs,rfl,hit,rest⟩
      exact repack (ProxyCaller.get_iff.mp hit).1 (repack (ih.mp rest) rfl)
    · intro done
      obtain ⟨v,hit,tail⟩ := unpack done
      obtain ⟨vs,rest,out⟩ := unpack tail
      cases out
      exact ⟨v,vs,rfl,ProxyCaller.get_iff.mpr ⟨hit,rfl⟩,ih.mpr rest⟩

def Dense (h : Memory) (i : ObjectId) (n : Nat) (xs : List V) :=
  ∃ l, Runs machine (get i lengthKey) h l h ∧
    Test262.Properties.same l (num n) = true ∧ Cells h i 0 n xs

theorem reads : Dense h i n xs ↔ dense h i n = some xs := by
  unfold dense
  constructor
  · rintro ⟨l,hit,ok,rest⟩
    exact repack (ProxyCaller.get_iff.mp hit).1 (repack (x:=())
      (by rw [guard,ite_eq_left ok];rfl) (cells.mp rest))
  · intro done
    obtain ⟨l,hit,tail⟩ := unpack done
    obtain ⟨_,ok,rest⟩ := unpack tail
    exact ⟨l,ProxyCaller.get_iff.mpr ⟨hit,rfl⟩,guarded ok,cells.mpr rest⟩

theorem width (ok : Cells h i n k xs) : xs.length = k := by
  induction k generalizing xs n with
  | zero => rw [Cells] at ok;rw [ok];rfl
  | succ k ih =>
    rw [Cells] at ok
    obtain ⟨v,vs,rfl,_,tail⟩ := ok
    exact congrArg Nat.succ (ih tail)

end JsProof.JSCert.Registered.ProxyDelegated
