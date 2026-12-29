import Test262AsyncAtomicBoundaryIndex

/-!
One fresh non-aliased shared buffer per worker. The History literal claim records the observed word at each DoWait load. It introduces no additional JavaScript read. All fills and the initial indexed write are ordinary writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)

open AtomicImmediate (Immediate coerce choose Timeout Delay)

def expect (big : Bool) (n : Int) :=
  let f := format (element big)
  f.interpret (residue f.width n)

def wait (big : Bool) (arg : Scalar) (timeout : Timeout) (observed : Int) : Option Answer := do
  let x ← AtomicCell.integer (format (element big)) arg
  let (_,d) ← coerce {} timeout
  choose (expect big x) observed d

theorem wait_iff :
    wait big arg timeout observed = some answer ↔
      ∃ x d events, AtomicCell.integer (format (element big)) arg = some x ∧
        coerce {} timeout = some (events,d) ∧ Immediate (expect big x) observed d answer := by
  constructor
  · intro ok
    obtain ⟨x,converted,next⟩ := unpack ok
    obtain ⟨⟨events,d⟩,timeout',read⟩ := unpack next
    exact ⟨x,d,events,converted,timeout',AtomicImmediate.choose_iff.mp read⟩
  · rintro ⟨x,d,events,converted,timeout',read⟩
    exact repack converted (repack timeout' (AtomicImmediate.choose_iff.mpr read))

theorem immediate (big : Bool) :
    wait big (literal big 0) (.literal .zero) 0 = some .timed ∧
    wait big (literal big 37) (.literal .zero) 0 = some .mismatch ∧
    wait big (literal big 0) .omitted 37 = some .mismatch := by
  cases big <;> exact ⟨rfl,rfl,rfl⟩

def start (big : Bool) : List Instruction :=
  [.shared 0 (.write false (literal big 0)) .discard,
   .shared 0 (.read true) (.literal (literal big 0) []),
   .shared 0 (.read true) (.literal (literal big 0) [])]

def loop (big : Bool) : Boundary :=
  ⟨literal big 0,literal big 37,.read true,literal big 37,[]⟩

theorem checked (big : Bool) :
    AtomicViews.Verified (loop big) (element big) ⟨.read,37,37⟩ :=
  AtomicViews.verified (by cases big <;> rfl)

theorem load_zero (big : Bool) :
    Transfer (format (element big)) 0 (.read true) ⟨.read,0,0⟩ := by
  apply AtomicCell.transfer_iff.mp
  cases big <;> kernel_rfl

theorem setup (big little : Bool) (h : Bytes) :
    ∃ k, History (element big) little h (start big) k ∧
      (span (element big) little 0).read k = 0 := by
  let e := element big
  let slot := span e little 0
  let r : Reply := ⟨.write,0,residue (format e).width 0⟩
  let store := memory h slot (.write false (literal big 0)) r
  let k := store.commit slot h
  have valid := (checked big).clear
  have done : store.Checked (format e) := ⟨.write valid,rfl⟩
  have zero : slot.read k = 0 := by
    have eq := Record.observes (h := h) done (AtomicViews.widths e little 0).1 rfl
    exact eq.trans (show r.word = 0 by cases big <;> rfl)
  have found : Transfer (format e) (slot.read k) (.read true) ⟨.read,0,0⟩ := by
    rw [zero]
    exact load_zero big
  have expectZero : (format e).box 0 = (literal big 0).value := by cases big <;> rfl
  have read : Accessed e little k (.shared 0 (.read true) (.literal (literal big 0) [])) k :=
    .shared (by decide) found expectZero
  exact ⟨k,.cons (.shared (by decide) (.write valid) True.intro)
    (.cons read (.cons read .nil)),zero⟩

def code (big : Bool) (gs : List Generator) :=
  start big ++ (loop big).body gs

theorem history (big little : Bool) (gs : List Generator) (h : Bytes) :
    ∃ k, History (element big) little h (code big gs) k ∧
      ∀ t, History (element big) little h (code big gs) t → k = t := by
  obtain ⟨k,first,_⟩ := setup big little h
  obtain ⟨t,last⟩ := (checked big).loop little gs k
  have full := first.append last
  exact ⟨t,full,fun _ => full.unique⟩

/-- Fresh result objects retain the caller heap and the empty waiter
projection. Only the capability counter advances. -/
theorem publish (answer : Answer) (h : AtomicImmediate.World S) (proto : Objects.ObjectId)
    (ops : Objects.Calls (AtomicImmediate.External S)) :
    let (id,k) := AtomicImmediate.publish h proto answer
    h.node id = none ∧
    Objects.get ops k id AtomicImmediate.asyncKey (.object id) 1 =
      some (.normal (.primitive (.flag false)),k) ∧
    Objects.get ops k id AtomicImmediate.valueKey (.object id) 1 =
      some (.normal (.primitive (.text answer.string)),k) ∧
    k.extra.waiters = h.extra.waiters ∧ k.extra.jobs = h.extra.jobs :=
  ⟨(AtomicImmediate.fresh h proto answer).1,
   (AtomicImmediate.reads h proto answer ops).1,
   (AtomicImmediate.reads h proto answer ops).2,rfl,rfl⟩

end JsProof.Test262.AsyncAtomicBoundary
