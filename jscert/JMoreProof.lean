import JStoreProof
import JCommonProof
namespace JsProof.JSCert.Typed.Total
open Concrete Objects Values
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def Mapped (m : T) := ∀ e ∈ m.args, 1 < e.args.length

theorem getKeyOK {m : T} (h : m.ok = true) (g : Mapped m) (k d : T) (hd : d.ok = true) : (getKey m k d).ok = true := by
  unfold getKey
  cases he : m.args.find? (fun p => p.atN 0 == k) with
  | none => exact hd
  | some e =>
    have mem := List.mem_of_find?_eq_some he
    exact okAt (List.all_eq_true.mp (goodArgs h) e mem) (g e mem)

theorem slotOK {o : T} (h : IsObj o) (g : Mapped (o.atN 2)) (k : String) : (slot o k).ok = true := by
  obtain ⟨a,c,m,rfl,hc,hm⟩ := h
  change Mapped m at g
  unfold slot
  simp only [T.atN,T.args,List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]
  split
  · cases a.prototype <;> simp [loc,nullV,T.ok]
  · simp [flag,T.ok]
  · exact hc
  · apply getKeyOK hm g
    split <;> exact goodAtom _

theorem ownKeysOK (s l xs : T) (b : Bool) : (ownKeys s l xs b).ok = true := by
  unfold ownKeys
  split <;> simp [no,flag,T.ok]

theorem propertyOK (s l : T) (k : List Nat) (v : T) :
   ((compute {} "object_property" [s,l,units k,v]).getD (.fault "object_property")).ok = true := by
  have ha : numeric "object_property" [s,l,units k,v] = none := by rfl
  have hd : descriptors "object_property" [s,l,units k,v] = none := by rfl
  have hh : ∃ b, heapOps "object_property" [s,l,units k,v] = some (flag b) := by
    change ∃ b, (match (getObj s l).atN 0 with
      | .obj o => some (flag (opt T.attr (o.own (.string k)) == v))
      | _ => some no) = some (flag b)
    split <;> exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := hh
  unfold compute
  rw [ha,hd,hb]
  change (flag b).ok = true
  simp [flag,T.ok]

theorem allocOK {s l e : T} (h : s.ok = true) (g : l.ok = true) (a : e.ok = true)
    (hi : 2 < s.args.length) {i : Int} (eq : s.atN 2 = .z i) :
    (allocEnv s l e).ok = true := by
  unfold allocEnv
  rw [eq]
  simp only [pair,T.ok,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,envWriteOK (setOK 2 h (by simp [T.ok])) (by simp [T.ok]) a ?_⟩
  · simp [ls,T.ok,goodArgs g]
  · simp [T.replaceAt,T.args] at *; omega

theorem writeDeclOK {s l k m v : T} (hs : s.ok = true) (hl : l.ok = true) (hk : k.ok = true)
    (hm : m.ok = true) (hv : v.ok = true) (len : 1 < s.args.length)
    (mapOK : Mapped (s.atN 1))
    (decl : (getKey (s.atN 1) l).tag = "env_record_decl" → 0 < (getKey (s.atN 1) l).args.length) :
    ((compute {} "env_record_write_decl_env" [s,l,k,m,v]).getD (.fault "env_record_write_decl_env")).ok = true := by
  let e := getKey (s.atN 1) l
  change (if e.tag == "env_record_decl" then envWrite s l (envDecl (putKey (e.atN 0) k (pair m v))) else s).ok = true
  split
  · rename_i hx
    apply envWriteOK hs hl _ len
    have he : e.ok = true := getKeyOK (okAt hs len) mapOK l absent (goodAtom _)
    have hd := okPut (okAt he (decl (by simpa using hx))) hk (show (pair m v).ok = true by simp [pair,T.ok,hm,hv])
    simp [envDecl,T.ok,hd]
  · exact hs
end JsProof.JSCert.Typed.Total
