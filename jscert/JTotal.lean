import JFunctions
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def Safe {s : Ty} (x : E s) := Has s x.val ∧ x.val.ok = true
theorem safe {s} (x : E s) (h : x.val.ok = true) : Safe x := ⟨x.property,h⟩

def route (k : String) (n : Nat) := catalog.find? (fun (name,m,_) => name == k && m == n)
theorem node {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"node")) (h : xs.all T.ok = true) :
    (op {} k xs).ok = true := by
  unfold route at r
  simp [op, h,r,T.ok]
theorem calcOp {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"compute")) (h : xs.all T.ok = true)
    (hc : ((compute {} k xs).getD (.fault k)).ok = true) :
    (op {} k xs).ok = true := by
  unfold route at r
  simpa [op,h,r] using hc
end JsProof.JSCert.Typed.Total
