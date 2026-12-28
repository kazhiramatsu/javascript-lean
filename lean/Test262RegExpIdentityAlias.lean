import Test262RegExpObservation
import Test262RegExpUndefined

/-! The function-call shortcut returns the original identity before
any source, flags or prototype lookup for a new receiver. A data
write on the first name can then be read from the second. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIdentity
open Objects
open Values (Number)
open RegExpModifier (Source Entered createRx entered ctorName)
open RegExpUndefined (Form initial)
open RegExpCopy (operations native identified)
open StringFlags (Realm original prototype)
open RegExpMatch (Lookup)
open RegExpMatchReject (put written)
open PrimitiveHome (key)

def intrinsic : Found :=
  ⟨prototype,.data (.object StringMatchIterator.ctor) true false true⟩

def same (r : Realm) (i : ObjectId) :=
  native r.heap i && decide (search r.heap i SpeciesConstructor.ctorKey 3 = some (some intrinsic))

def Identity (s : Source) (r : Realm) (i : ObjectId) :=
  RegExpDispatch.Ran (operations r.scope i s.x.pattern) (original r.scope)
    .call r.heap i .undef (.normal (.reuse i),r.heap)

theorem identity (ok : same r i = true) (s : Source) : Identity s r i := by
  obtain ⟨mark,found⟩ := Bool.and_eq_true_iff.mp ok
  exact RegExpDispatch.identity (identified mark r.scope)
    ⟨_,search_iff.mpr (of_decide_eq_true found),read_iff.mpr rfl⟩ _

structure Probe where
  name : String
  write : Nat
  expect : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def num (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))

def Probe.lookup (p : Probe) (i : ObjectId) : Lookup :=
  ⟨i,key p.name,num p.expect⟩

def probe (p : Probe) (r : Realm) (i : ObjectId) :=
  if search r.heap i (key p.name) 3 = some none then
    match put r.heap i (key p.name) (num p.write) with
    | some t => (p.lookup i).check t
    | none => false
  else false

def Probed (p : Probe) (r : Realm) (i : ObjectId) :=
  Search r.heap i (key p.name) 3 none ∧
  ∃ t, Objects.Set StringScripts.getter r.heap i (key p.name) (num p.write) (.object i) 3
    (.normal true,t) ∧ (p.lookup i).Read t

theorem probed (ok : probe p r i = true) : Probed p r i := by
  unfold probe at ok
  split at ok
  next missing =>
    split at ok
    next t hit => exact ⟨search_iff.mpr missing,t,written hit,Lookup.read ok⟩
    next => cases ok
  next => cases ok

def aliasCheck (s : Source) (f : Form) (p : Probe) :=
  match createRx (initial f) s with
  | some (_,i,r) =>
    (ctorName.check r.heap && RegExpUndefined.check r.heap f) && (same r i && probe p r i)
  | none => false

def Aliased (s : Source) (f : Form) (p : Probe) :=
  ∃ term i r, Entered (initial f) s term i r ∧ ctorName.Read r.heap ∧
    RegExpUndefined.Evaluated r.heap f .undef ∧ Identity s r i ∧ Probed p r i

theorem aliased (ok : aliasCheck s f p = true) : Aliased s f p := by
  unfold aliasCheck at ok
  split at ok
  next q i r hit =>
    obtain ⟨resolve,call⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨name,arg⟩ := Bool.and_eq_true_iff.mp resolve
    obtain ⟨same,result⟩ := Bool.and_eq_true_iff.mp call
    exact ⟨q,i,r,entered hit,Lookup.read name,RegExpUndefined.evaluated arg,
      identity same s,probed result⟩
  next => cases ok

end JsProof.Test262.RegExpIdentity
