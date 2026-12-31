import Test262ArgumentIteratorFramesForeign

/-! The function array contains distinct opaque closure references starting at object 2. Iteration uses the values iterator over a fresh dense array. Function bodies have no references to the outer array or loop variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def references (k : Nat) : Nat → List V
  | 0 => []
  | n+1 => .object k :: references (k+1) n

def traversed (n : Nat) : Option (List V) := do
  let a ← Arrays.literal (some 0) ((references 2 n).map some)
  let h : Store := ⟨{}::a::List.replicate n {},()⟩
  let (vs,_) ← Indexed.collect ops (n+1) (begin h 1)
  return vs

def Walked (n : Nat) (vs : List V) :=
  ∃ a t, Arrays.literal (some 0) ((references 2 n).map some) = some a ∧
    Indexed.Collected ops (begin ⟨{}::a::List.replicate n {},()⟩ 1) vs t

theorem walked {n vs} (ok : traversed n = some vs) : Walked n vs := by
  unfold traversed at ok
  obtain ⟨a,h,r⟩ := unpack ok
  obtain ⟨⟨_,t⟩,k,r⟩ := unpack r
  cases r
  exact ⟨a,t,h,(Indexed.collected k).1⟩

def calls (q : Actuals) : List Body → Bool
  | [] => true
  | b::bs => decide (invoke q b = some true) && calls q bs

inductive Performed (q : Actuals) : Nat → List V → List Body → Prop
  | endList {k} : Performed q k [] []
  | call {k vs b bs} : Invoked q b → Performed q (k+1) vs bs →
      Performed q k (.object k::vs) (b::bs)

theorem performed {q bs} (ok : calls q bs = true) (k : Nat) :
    Performed q k (references k bs.length) bs := by
  induction bs generalizing k with
  | nil => exact .endList
  | cons b bs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .call (invoked (of_decide_eq_true a)) (ih b _)

end JsProof.Test262.ArgumentIteratorFrames
