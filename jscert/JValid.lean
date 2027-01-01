import JTotal
namespace JsProof.JSCert.Typed.Total
open Concrete Objects Values
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem preOk (k : String) (h : preNames.idxOf k < preNames.length) :
    (pre k).ok = true := by simp [pre,h,loc,T.ok]
theorem preRoute {k} (h : route k 0 = some (k,0,"pre")) (hp : preNames.idxOf k < preNames.length) :
    (op {} k []).ok = true := by
  unfold route at h
  change catalog.find? (fun (name,n,_) => name == k && n == ([] : List T).length) = _ at h
  simp only [List.length_nil] at h
  simp [op,h,preOk k hp]
theorem textRoute {k s} (h : route k 0 = some (k,0,"text")) (hl : literals.find? (·.1 == k) = some (k,s)) :
    (op {} k []).ok = true := by
  unfold route at h
  simp [op,h,hl,text,units,T.ok]
theorem goodAtom (s : String) : (atom s).ok = true := by simp [atom,T.ok]
theorem goodAs {x : T} (h : x.ok = true) : (asVal x).ok = true := by
  cases x <;> simp_all [asVal,num,T.ok]
theorem goodResult (s : String) {x l : T} (h : x.ok = true) (g : l.ok = true) :
    (result s x l).ok = true := by simp [result,T.ok,goodAtom,goodAs h,g]
theorem goodString (x : Datum) : (toStr x).ok = true := by
  cases x <;> simp [toStr,text,units,T.ok]
theorem goodAcc (x : Option Nat) : (acc x).ok = true := by
  cases x <;> simp [acc,loc,undef,T.ok]
theorem goodArgs {x : T} (h : x.ok = true) : x.args.all T.ok = true := by
  cases x <;> simp_all [T.args,T.ok]
theorem okAt {x : T} {i : Nat} (h : x.ok = true) (hi : i < x.args.length) : (x.atN i).ok = true := by
  simp [T.atN,hi]
  exact List.all_eq_true.mp (goodArgs h) _ (List.getElem_mem hi)
theorem setOK {x v : T} (i : Nat) (h : x.ok = true) (g : v.ok = true) : (x.replaceAt i v).ok = true := by
  simp only [T.replaceAt,T.ok,List.all_eq_true]
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with h'|h'
  · exact List.all_eq_true.mp (goodArgs h) _ h'
  · exact h' ▸ g
end JsProof.JSCert.Typed.Total
