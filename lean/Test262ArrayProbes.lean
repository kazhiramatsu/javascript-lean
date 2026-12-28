import Test262ArrayProbesRead

/-!
Both runs begin with identical accessor definitions. The ordinary
Script reaches the nonconfigurable accessor. Its strict control
ends at the triggering getter and retains the partial shrink.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayProbes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (source control expected arrayProto)
open Assign (lengthKey indexKey)
open ArraySearch (Method Request Trail Searches)
open ArrayBarrier (Getters Phase Memory Snapshot install installed matching retained_snapshot
  Retained call base field Installed)
open ArrayHost (methodName methodRef)

def Complete (p : Program) (a b : Trail Phase) :=
  ∃ h, p.setup = some h ∧
    Get (call p.defs false) h source (key (methodName p.method)) (.object source)
      h.nodes.length (.normal (.object (methodRef p.method)),h) ∧
    Searches (base p.defs false) h p.request a ∧ normal p a = true ∧
    Searches (base p.defs true) h p.request b ∧ rejected p b = true

def verify (mode : Option Bool) (p : Program) :=
  decide (mode = some false) && p.run.isSome

def Passed (mode : Option Bool) (p : Program) :=
  mode = some false ∧ ∃ a b, Complete p a b

variable {p : Program} {a b : Trail Phase} {mode : Option Bool}

theorem complete (ok : p.run = some (a,b)) : Complete p a b := by
  obtain ⟨h,ready,rest⟩ := unpack ok
  obtain ⟨_,found,rest⟩ := unpack rest
  obtain ⟨_,normal,rest⟩ := unpack rest
  obtain ⟨_,works,rest⟩ := unpack rest
  obtain ⟨_,failed,rest⟩ := unpack rest
  obtain ⟨_,check,done⟩ := unpack rest
  cases done
  exact ⟨h,ready,Iteration.Indexed.get_data (of_decide_eq_true (guarded found)) _,
    (ArraySearch.run_iff.mp normal).1,guarded works,(ArraySearch.run_iff.mp failed).1,
    guarded check⟩

theorem successful_match (ok : Complete p a b) :
    ∃ h q t prior pos v, p.setup = some h ∧
      ArraySearch.prepare (base p.defs false) h p.request = some (.normal q,t) ∧
      ArraySearch.Prefix q t 0 prior pos ∧ pos < q.window.count ∧
      p.defs.fixed = q.window.index pos ∧
      q.atPosition prior pos = some (.normal (some v),a.heap) ∧
      ArraySearch.equal q.method v q.needle = true := by
  obtain ⟨_,ready,_,ran,checked,_,_⟩ := ok
  obtain ⟨_,_,_,hit,_⟩ := observed checked
  cases ran with
  | typeError | thrown => cases hit
  | ready prep visits =>
    obtain ⟨_,_,_,prefix_,lt,key,_,seen,matched⟩ := visits.first hit
    exact ⟨_,_,_,_,_,_,ready,prep,prefix_,lt,key,seen,matched⟩

theorem strict_trigger (ok : Complete p a b) :
    ∃ h q t prior pos, p.setup = some h ∧
      ArraySearch.prepare (base p.defs true) h p.request = some (.normal q,t) ∧
      ArraySearch.Prefix q t 0 prior pos ∧ pos < q.window.count ∧
      p.defs.trigger = q.window.index pos ∧
      q.atPosition prior pos = some (.typeError,b.heap) := by
  obtain ⟨_,ready,_,_,_,ran,checked⟩ := ok
  obtain ⟨_,_,_,error,last⟩ := abrupt checked
  cases ran with
  | typeError | thrown => cases last
  | ready prep visits =>
    obtain ⟨_,_,prefix_,lt,seen,key⟩ := visits.type_error error
    exact ⟨_,_,_,_,_,ready,prep,prefix_,lt,Option.some.inj (last.symm.trans key),seen⟩

theorem partial_effect (ok : Complete p a b) :
    ∃ (s : Snapshot) (o : Object), a.heap.extra = .consumed s ∧ s.n = p.defs.requested ∧
      s.after.node source = some o ∧ Arrays.lengthOf o = some (p.defs.fixed+1,true) ∧
      o.own (indexKey p.defs.fixed) = some (.accessor (some control) none true false) ∧
      (∀ m : Arrays.SetLength.Methods Unit,
        Arrays.SetLength.Invoked m source (.assign false (num s.n)) s.before
          (.normal (num s.n),s.after) ∧
        Arrays.SetLength.Invoked m source (.assign true (num s.n)) s.before (.typeError,s.after)) ∧
      b.result = .typeError ∧ b.keys.getLast? = some p.defs.trigger := by
  obtain ⟨_,_,_,_,yes,_,no⟩ := ok
  obtain ⟨s,phase,⟨n,o,node,len,kept⟩,_⟩ := observed yes
  obtain ⟨_,_,_,bad,last⟩ := abrupt no
  exact ⟨s,o,phase,n,node,len,kept,s.evidence.both,bad,last⟩

theorem sound (ok : verify mode p = true) : Passed mode p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some pair =>
    obtain ⟨a,b⟩ := pair
    exact ⟨ok.1,a,b,complete ran⟩

def Pass (mode : Option Bool) (strict : Bool) (effective : String) : Prop :=
  mode = some strict ∧ strict = false ∧
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed mode p

theorem passOne {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify (some strict) p = true) : Pass (some strict) strict (script strict src) :=
  ⟨rfl,Option.some.inj (sound checked).1,ts,p,lexedWith lexAll bind comment lex strict,
    read,sound checked⟩
end JsProof.Test262.ArrayProbes
