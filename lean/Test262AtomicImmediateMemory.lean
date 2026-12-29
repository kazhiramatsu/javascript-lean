import Test262AtomicImmediateReply

/-!
Index zero at byte offset zero, with fixed shared memory and one agent. A
successful comparison is realized by a non-tearing sequentially consistent
read on either byte order. The comparison value is narrowed before use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicImmediate
open Objects.TypedArrays (Element Fixed Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar)

open Objects.DataViews (residue)
open AtomicCell (Record Serial firstIndex)

structure Environment where
  layout : Layout
  defs : Context
  deriving Lean.ToExpr, Repr

def admitted (l : Layout) : Bool :=
  l.shared && decide (l.count = 4 ∨ l.count = 8)

def fmt (l : Layout) : Format := TypedArrayResize.format l.fixed.record.view.element
def area (l : Layout) (little : Bool) := l.fixed.span little 0

theorem gate (ok : admitted l = true) :
    AtomicAccess.access .waitAsync l.target firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
    AtomicAccess.access .store l.target firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) := by
  cases l with
  | mk big shared n =>
    obtain ⟨shared',n'⟩ := (Bool.and_eq_true _ _).mp ok
    change shared = true at shared'
    change decide (n = 4 ∨ n = 8) = true at n'
    subst shared
    rcases of_decide_eq_true n' with rfl|rfl <;> cases big <;> exact ⟨rfl,rfl⟩

theorem sized (ok : admitted l = true) (little : Bool) :
    l.fixed.record.length = some l.count ∧
    (area l little).width = (fmt l).width ∧
    (area l little).start + (area l little).width ≤ l.count * l.fixed.record.view.element.bytes := by
  cases l with
  | mk big shared n =>
    obtain ⟨_,n'⟩ := (Bool.and_eq_true _ _).mp ok
    change decide (n = 4 ∨ n = 8) = true at n'
    rcases of_decide_eq_true n' with rfl|rfl <;> cases big <;> exact ⟨rfl,rfl,of_decide_eq_true rfl⟩

def compared (l : Layout) (x : Int) : Int :=
  (fmt l).interpret (residue (fmt l).width x)

def inspected (l : Layout) (word : Nat) : Record :=
  ⟨⟨.read true,.discard⟩,word,⟨.read,(fmt l).interpret word,word⟩⟩

structure Query where
  expected : Scalar
  timeout : Timeout
  deriving Lean.ToExpr, DecidableEq, Repr

structure Response where
  trace : List Dispatch
  answer : Answer
  deriving DecidableEq, Repr

def respond (env : Environment) (word : Nat) (q : Query) : Option Response := do
  guard (admitted env.layout)
  let v ← AtomicCell.integer (fmt env.layout) q.expected
  let (trace,d) ← coerce env.defs q.timeout
  let a ← choose (compared env.layout v) (inspected env.layout word).reply.result d
  pure ⟨trace,a⟩

structure Responds (env : Environment) (word : Nat) (q : Query) (r : Response) : Prop where
  valid : admitted env.layout = true
  branch : ∃ n d, AtomicCell.integer (fmt env.layout) q.expected = some n ∧
    coerce env.defs q.timeout = some (r.trace,d) ∧
    Immediate (compared env.layout n) ((fmt env.layout).interpret word) d r.answer

theorem respond_iff : respond env word q = some r ↔ Responds env word q r := by
  constructor
  · intro ok
    rw [respond] at ok
    cases valid : admitted env.layout <;> rw [valid] at ok
    · cases ok
    obtain ⟨_,_,rest⟩ := unpack ok
    obtain ⟨n,a,rest⟩ := unpack rest
    obtain ⟨⟨trace,d⟩,b,rest⟩ := unpack rest
    obtain ⟨out,c,e⟩ := unpack rest
    cases e
    exact ⟨valid,n,d,a,b,choose_iff.mp c⟩
  · rintro ⟨ok,n,d,x,conv,answer⟩
    rw [respond,ok]
    exact repack (show guard true = some () from rfl)
      (repack x (repack conv (repack (choose_iff.mpr answer) rfl)))

theorem Responds.unique (one : Responds env word q a) (two : Responds env word q b) : a = b :=
  Option.some.inj ((respond_iff.mpr one).symm.trans (respond_iff.mpr two))

theorem Responds.memory (ok : Responds env word q r) (little : Bool) {h : Bytes}
    (seen : (area env.layout little).read h = word) :
    let l := env.layout
    let s := area l little
    AtomicAccess.access .waitAsync l.target firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
    Serial (fmt l) s [inspected l word] h h ∧
    (inspected l word).event (fmt l) s = ⟨.seqCst,true,s,some word,none⟩ := by
  exact ⟨(gate ok.valid).1,.cons seen ⟨.read,rfl⟩ .nil,rfl⟩

theorem Responds.empty_block (ok : Responds env 0 q r) (little : Bool) :
    Serial (fmt env.layout) (area env.layout little) [inspected env.layout 0] zeros zeros :=
  (ok.memory little (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)).2.1

theorem Responds.object (ok : Responds env word q r)
    (h : World S) (proto : Objects.ObjectId) (call : Objects.Calls (External S)) :
    let (id,k) := publish h proto r.answer
    h.node id = none ∧
    k.extra = {h.extra with nextCapability := h.extra.nextCapability + 1} ∧
    Objects.get call k id asyncKey (.object id) 1 = some (.normal (.primitive (.flag false)),k) ∧
    Objects.get call k id valueKey (.object id) 1 =
      some (.normal (.primitive (.text r.answer.string)),k) := by
  cases ok
  exact ⟨(fresh h proto r.answer).1,no_jobs h proto r.answer,reads h proto r.answer call⟩

end JsProof.Test262.AtomicImmediate
