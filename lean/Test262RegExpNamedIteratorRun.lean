import Test262RegExpNamedIteratorObserve

/-! All calls consult the same function binding and thread the heap,
including earlier closure environments, into subsequent calls. -/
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
open RegExpTextCollect (undefSite)
open RegExpBorrowedText (Local local_binding)

structure Row where
  subject : Text
  pattern : Text
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  names : Names
  rows : List Row
  deriving Lean.ToExpr

structure Active where
  site : Site
  iterator : Iterator
  array : ObjectId
  size : Nat
  heap : World

def build (n : Names) (h : World) (r : Row) : Option Active := do
  guard ((callee n).check h)
  let (x,q,t) ← start h r.pattern r.subject
  guard (undefSite.check t)
  let (i,u) ← arguments t r.expected
  let len := r.expected.length
  let (a,v) ← project len i u
  return ⟨x,q,a,len,v⟩

def finish (c : Active) : Option World :=
  drain c.site c.iterator c.array c.size .active c.heap 0 c.size

def step (n : Names) (h : World) (r : Row) := (build n h r).bind finish

def Step (n : Names) (h : World) (r : Row) (w : World) :=
  (callee n).Read h ∧ ∃ x q t i u a v, Started h r.pattern r.subject x q t ∧
    undefSite.Read t ∧ Arrays.Creates RegExpGroupView.factory t (contents r.expected) i u ∧
    Local n.iter (.object q.id) ∧ Local n.expected (.object i) ∧ Projected i u a v ∧
    Compared n x q a r.expected.length .active v 0 r.expected.length w

theorem stepped (ok : step n h r = some w) : Step n h r w := by
  obtain ⟨c,hit,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,look,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨x,q,t⟩,begin,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,u⟩,arg,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,v⟩,mapped,hit⟩ := Assign.bind_some_iff.mp rest
  cases hit
  exact ⟨(callee n).read (GeneratorMeta.guarded look),x,q,t,i,u,a,v,started begin,
    undefSite.read (GeneratorMeta.guarded found),Arrays.create_iff.mp arg,
    local_binding _ _,local_binding _ _,projected mapped,compared n done⟩

abbrev run (n : Names) := WorldReplay.run (step n)

inductive Runs (n : Names) : World → List Row → World → Prop where
  | done : Runs n h [] h
  | next : Step n h r t → Runs n t tail u → Runs n h (r::tail) u

theorem runs (ok : run n h rows = some u) : Runs n h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨t,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih tail)

def check (p : Program) :=
  !p.rows.isEmpty && ((setup p.names).bind fun h => run p.names h p.rows).isSome

def Verified (p : Program) :=
  p.rows ≠ [] ∧ ∃ h t, Prepared p.names h ∧ Runs p.names h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨nonempty,hit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(by intro no;rw [no] at nonempty;cases nonempty),?_⟩
  cases init : setup p.names with
  | none => rw [init] at hit;cases hit
  | some h =>
    change (Option.bind (setup p.names) _).isSome = true at hit
    rw [init] at hit
    change (run p.names h p.rows).isSome = true at hit
    cases result : run p.names h p.rows with
    | none => rw [result] at hit;cases hit
    | some t => exact ⟨h,t,prepared init,runs result⟩

end JsProof.Test262.RegExpNamedIterator
