import Test262RegExpNamedIteratorQueue

/-! compareIterator checks length at every loop test. It reads a
validator after a non-final next and before invoking it on the value.
The terminal step checks done and the actual undefined result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open RegExpBorrowedText (Local local_binding)
open RegExpGroupView (child Child accessed)
open RegExpTextCollect (arrowNode)
open RegExpExec (Phase)
open RegExpActions (Observed)
open Assign (indexKey lengthKey)
open Values.Number (ofNat)

def validate (h : World) (a i v : ObjectId) : Option Unit := do
  let fn ← child h a (indexKey i)
  guard (decide (h.node fn = some arrowNode))
  let m ← closed fn h.extra.locals
  guard (RegExpReferences.agrees h m v)

def Validated (n : Names) (h : World) (a i v : ObjectId) :=
  ∃ fn m, Child h a (indexKey i) fn ∧ h.node fn = some arrowNode ∧
    closed fn h.extra.locals = some m ∧ Local n.captured (.object m) ∧
    Local n.observed (.object v) ∧ RegExpReferences.Agrees h m v

theorem validated (n : Names) (hit : validate h a i v = some ()) : Validated n h a i v := by
  obtain ⟨fn,getFn,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨_,live,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨m,cap,rest⟩ := Assign.bind_some_iff.mp rest
  exact ⟨fn,m,accessed getFn,of_decide_eq_true (GeneratorMeta.guarded live),
    cap,local_binding _ _,local_binding _ _,RegExpReferences.agreement (GeneratorMeta.guarded rest)⟩

def length (a size : Nat) : RegExpMatch.Lookup :=
  ⟨a,lengthKey,.primitive (.number (ofNat size))⟩

def drain (x : Site) (q : Iterator) (a size : Nat) : Phase → World → Nat → Nat → Option World
  | phase,h,i,0 => do
    guard ((length a size).check h && !(ofNat i).lt (ofNat size))
    let r ← next x q phase h
    if r.result = none then return r.heap
    none
  | phase,h,i,len+1 => do
    guard ((length a size).check h && (ofNat i).lt (ofNat size))
    let r ← next x q phase h
    let some v := r.result | none
    if validate r.heap a i v = some () then drain x q a size r.phase r.heap (i+1) len else none

inductive Compared (n : Names) (x : Site) (q : Iterator) (a size : Nat) :
    Phase → World → Nat → Nat → World → Prop where
  | stop : (length a size).Read h → (ofNat i).lt (ofNat size) = false →
      Returned x q phase h r → Observed r none true →
      r.phase = .completed → Compared n x q a size phase h i 0 r.heap
  | more : (length a size).Read h → (ofNat i).lt (ofNat size) = true →
      Returned x q phase h r → Observed r (some v) false →
      Validated n r.heap a i v → Compared n x q a size r.phase r.heap (i+1) len t →
      Compared n x q a size phase h i (len+1) t

theorem compared (n : Names) (ok : drain x q a size phase h i len = some t) :
    Compared n x q a size phase h i len t := by
  induction len generalizing phase h i with
  | zero =>
    obtain ⟨_,test,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨read,e⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded test)
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp ok
    have ran := returned step
    have observe := ran.observed
    split at rest
    next done =>
      cases rest
      rw [done] at observe
      exact .stop ((length a size).read read) (Bool.not_eq_true' _ |>.mp e)
        ran observe (by rw [ran.captured,done];rfl)
    next => cases rest
  | succ len ih =>
    obtain ⟨_,test,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨read,e⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded test)
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp ok
    have ran := returned step
    have observe := ran.observed
    split at rest
    next v found =>
      rw [found] at observe
      split at rest
      next yes =>
        exact .more ((length a size).read read) e ran observe (validated n yes) (ih rest)
      next => cases rest
    next => cases rest

end JsProof.Test262.RegExpNamedIterator
