import Test262AtomicAgentWord
import Test262AtomicAgentCatch

/-!
Complete the closed worker body without entering a waiter list. Successful byte accesses and callback exceptions are both retained. A pair of catches publishes both results only after both calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

inductive Body where
  | leave
  | store
  | fractional
  | raises (scope : Bindings) (first second : Trial)
  deriving Repr, Lean.ToExpr

structure Summary where
  messages : List Text
  accesses : List Record
  exceptions : List Failure

def writeReport (v : View) : Summary :=
  ⟨[spelling v,AtomicImmediate.Answer.mismatch.string],fill v,[]⟩
def twoMismatches : Summary :=
  ⟨[AtomicImmediate.Answer.mismatch.string,AtomicImmediate.Answer.mismatch.string],reads,[]⟩
def caughtReports (a b : Failure) : Summary := ⟨[a.report,b.report],[],[a,b]⟩

def worker (async : Bool) (v : View) : Body → Option Summary
  | .leave => some ⟨[],[],[]⟩
  | .store => some (writeReport v)
  | .fractional => if v = .cells ∧ async = false then some twoMismatches else none
  | .raises env p q => do
    let a ← attempt async v env p
    let b ← attempt async v env q
    pure (caughtReports a b)

inductive Executed : Bool → View → Body → Summary → Prop where
  | leave : Executed async v .leave ⟨[],[],[]⟩
  | write : (written v).Checked v.format →
      AtomicImmediate.choose (AtomicImmediate.compared v.layout 0)
        (inspected v.layout 42).reply.result .infinity = some .mismatch →
      spelling v = ascii "42" → Executed async v .store (writeReport v)
  | decimal : Decimal.Rounded false 2514 10 fraction →
      Objects.ArraySearch.truncate fraction = .natural 251 →
      AtomicImmediate.choose (AtomicImmediate.compared View.cells.layout 44)
        (inspected View.cells.layout 0).reply.result (AtomicImmediate.clamp (.ofNat 200)) =
          some .mismatch →
      AtomicImmediate.choose (AtomicImmediate.compared View.cells.layout 251)
        (inspected View.cells.layout 0).reply.result (AtomicImmediate.clamp (.ofNat 200)) =
          some .mismatch → Executed false .cells .fractional twoMismatches
  | faults : Caught async v env p a → Caught async v env q b →
      Executed async v (.raises env p q) (caughtReports a b)

theorem worker_iff : worker async v code = some summary ↔ Executed async v code summary := by
  constructor
  · intro ok
    cases code with
    | leave => cases ok; exact .leave
    | store => cases ok; exact .write (stored v).1 (mismatch v .infinity).2 (spelled v)
    | fractional =>
      rw [worker] at ok
      split at ok
      next allowed =>
        obtain ⟨rfl,rfl⟩ := allowed
        cases ok
        exact .decimal converted.1 converted.2.1 (mismatches _).1 (mismatches _).2
      next => cases ok
    | raises =>
      obtain ⟨_,a,more⟩ := unpack ok
      obtain ⟨_,b,done⟩ := unpack more
      cases done
      exact .faults (caught_iff.mp a) (caught_iff.mp b)
  · intro proof
    cases proof with
    | faults a b => exact repack (caught_iff.mpr a) (repack (caught_iff.mpr b) rfl)
    | leave | write | decimal => rfl

theorem Executed.memory (ok : Executed async v body summary) (little : Bool) :
    ∃ k, Serial v.format (v.data little) summary.accesses zeros k ∧
      Ordered summary.accesses := by
  cases ok with
  | leave | faults => exact ⟨zeros,.nil,fun _ bad => by cases bad⟩
  | write => exact ⟨_,(changed _ little).1,(stored _).2.2⟩
  | decimal => exact ⟨zeros,(untouched little).1,(untouched little).2⟩

theorem Executed.unique (one : Executed async v code first)
    (other : Executed async v code next) : first = next :=
  Option.some.inj ((worker_iff.mpr one).symm.trans (worker_iff.mpr other))

theorem Executed.shared (ok : Executed async v body summary) (little : Bool)
    (walk : Steps (initial summary.messages) trace last) (done : Finished last)
    (weave : Merge summary.accesses (counterLog v trace) order) :
    ∃ t, Together v.format (v.data little) (v.counter little) order zeros t ∧
      (v.data little).read t =
        (v.data little).read (AtomicCell.commit (v.data little) summary.accesses zeros) ∧
      (v.counter little).read t = 1 ∧ last.received = summary.messages := by
  obtain ⟨_,serial,sc⟩ := ok.memory little
  obtain ⟨t,realized,endData,endFlag⟩ := interleaved v little walk done serial sc weave
  rw [serial.exact]
  exact ⟨t,realized,endData,endFlag,received_all walk done⟩

end JsProof.Test262.AtomicAgent
