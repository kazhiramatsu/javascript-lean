import Test262ArrayHasCapture

/-!
No assertion is needed to make a throwing helper observable. Require
normal completion and a full trace of HasProperty calls on the proxy.
The offset side effect leaves an empty array before the first inquiry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

def Complete (p : Program) (h t : Memory) (tr : Trail Events) :=
  p.setup = some h ∧ resolved p h = true ∧
  (∀ strict, Arrays.SetLength.Invoked sizeOps source (.assign strict (num 0)) h
      (.normal (num 0),t)) ∧
  Get ArraySize.inert t source lengthKey (.object source) t.nodes.length
      (.normal (num 0),t) ∧
  ArraySearch.prepare (ops p) h p.request = some (.normal p.query,t) ∧
  Searches (ops p) h p.request tr ∧ tr.result = .normal none ∧
  tr.keys = ArraySearch.schedule p.query.window 0 p.input.length ∧
  Trace t tr.keys tr.heap ∧ tr.heap.nodes = t.nodes ∧
  tr.heap.extra = (tr.keys.map indexKey).reverse

def verify (helper : Bool) (p : Program) := helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = true ∧ ∃ h t tr, Complete p h t tr

variable {helper : Bool} {p : Program} {h t : Memory} {tr : Trail Events}

theorem complete (ok : p.run = some (h,t,tr)) : Complete p h t tr := by
  obtain ⟨_,cap,rest⟩ := unpack ok
  obtain ⟨_,ready,rest⟩ := unpack rest
  obtain ⟨_,access,rest⟩ := unpack rest
  obtain ⟨_,clear_,rest⟩ := unpack rest
  obtain ⟨_,status,rest⟩ := unpack rest
  obtain ⟨_,walk,rest⟩ := unpack rest
  obtain ⟨_,seen,last⟩ := unpack rest
  cases last
  have sz := of_decide_eq_true (guarded cap)
  obtain ⟨read,blank⟩ := Bool.and_eq_true_iff.mp (guarded status)
  obtain ⟨miss,len⟩ := of_decide_eq_true (guarded seen)
  have start := captured sz ready clear_
  have scan := (ArraySearch.scan_iff.mp walk).1
  have log := traced sz.2 scan miss
  have order := scan.schedule
  rw [len] at order
  have end_ := log.events
  rw [of_decide_eq_true blank,List.append_nil] at end_
  exact ⟨ready,guarded access,shrink clear_,Indexed.get_data (of_decide_eq_true read) _,
    start,.ready start scan,miss,order,log,end_⟩

theorem fully_scanned (ok : Complete p h t tr) :
    tr.heap.extra = ((ArraySearch.schedule p.query.window 0 p.input.length).map indexKey).reverse ∧
    ArraySearch.run (ops p) h p.request p.input.length = some tr := by
  obtain ⟨_,_,_,_,_,ran,_,keys,_,_,log⟩ := ok
  refine ⟨by rw [log,keys],ArraySearch.run_iff.mpr ⟨ran,?_⟩⟩
  rw [keys]
  suffices ∀ i n, (ArraySearch.schedule p.query.window i n).length ≤ n from this _ _
  intro i n
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_succ (ih _)

theorem sound (ok : verify helper p = true) : Passed helper p := by
  rw [verify,Bool.and_eq_true] at ok
  cases ran : p.run with
  | none => rw [ran] at ok;cases ok.2
  | some z =>
    obtain ⟨a,b,c⟩ := z
    exact ⟨ok.1,_,_,_,complete ran⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArrayHas
