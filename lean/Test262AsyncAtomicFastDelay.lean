import Test262AsyncAtomicAgent

/-!
Track the exact negative literal, ordinary valueOf fallback and @@toPrimitive. Only a zero effective timeout can return on the fresh zero word.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

inductive Parameter where
  | minusFive
  | argument (arg : Timeout)
  deriving Lean.ToExpr, Repr

/-- Keep the exact source number in parameter conversion. The existing
integer timeout fragment uses -1 as its only negative literal. -/
def numeric (ctx : Context) : Parameter → Option (List Dispatch × Number)
  | .minusFive => some ([],.ofInt (-5))
  | .argument arg => do
    let (events,x) ← AtomicImmediate.invoked ctx arg
    let n ← x.num
    pure (events,n)

def normalized : Parameter → Timeout
  | .minusFive => .literal .negative
  | .argument arg => arg

theorem normalized_iff : AtomicImmediate.coerce ctx (normalized p) = some (events,d) ↔
    ∃ n, numeric ctx p = some (events,n) ∧ AtomicImmediate.clamp n = d := by
  cases p with
  | minusFive =>
    change some ([],Delay.zero) = some (events,d) ↔ _
    constructor
    · intro ok
      cases ok
      exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,val,rfl⟩
      cases val
      rfl
  | argument arg =>
    rw [normalized,AtomicImmediate.coerce_iff]
    constructor
    · rintro ⟨x,n,m,t,eq⟩
      exact ⟨n,repack m (repack t rfl),eq⟩
    · rintro ⟨n,num,eq⟩
      rw [numeric] at num
      obtain ⟨⟨_,x⟩,m,num⟩ := unpack num
      obtain ⟨_,t,num⟩ := unpack num
      cases num
      exact ⟨x,n,m,t,eq⟩

structure Report where
  suspended : Bool
  parameter : Parameter
  deriving Lean.ToExpr, Repr

def query (v : View) (r : Report) : Query := ⟨v.word 0,normalized r.parameter⟩

def runOne (v : View) (ctx : Context) (r : Report) :=
  AtomicImmediate.respond ⟨v.layout,ctx⟩ 0 (query v r)

def Accepted (v : View) (ctx : Context) (r : Report) (observed : Response) :=
  Responds ⟨v.layout,ctx⟩ 0 (query v r) observed

theorem runOne_iff : runOne v ctx r = some out ↔ Accepted v ctx r out :=
  AtomicImmediate.respond_iff

theorem Accepted.exact (ok : Accepted v ctx r observed) :
    observed.answer = .timed ∧ ∃ n,
      numeric ctx r.parameter = some (observed.trace,n) ∧ AtomicImmediate.clamp n = .zero := by
  obtain ⟨events,answer⟩ := observed
  obtain ⟨i,d,scalar,coerce,branch⟩ := ok.branch
  dsimp only at branch
  have zero : AtomicCell.integer (fmt v.layout) (v.word 0) = some 0 := by cases v <;> rfl
  have expected : i = 0 := Option.some.inj (scalar.symm.trans zero)
  subst i
  have same : AtomicImmediate.compared v.layout 0 = (fmt v.layout).interpret 0 := by
    cases v <;> rfl
  cases branch with
  | mismatch diff => exact False.elim (diff same)
  | timed _ isZero =>
    rw [isZero] at coerce
    exact ⟨rfl,normalized_iff.mp coerce⟩

theorem Accepted.unchanged (ok : Accepted v ctx r observed) (little : Bool)
    (h : Bytes) (observedZero : (v.data little).read h = 0) :
    Serial v.format (v.data little) [inspected v.layout 0] h h :=
  (ok.memory little observedZero).2.1

theorem Accepted.immediate (ok : Accepted v ctx r observed) (h : AtomicImmediate.World S)
    (proto : Objects.ObjectId) (call : Objects.Calls (AtomicImmediate.External S)) :
    let (id,k) := AtomicImmediate.publish h proto observed.answer
    h.node id = none ∧
    k.extra = {h.extra with nextCapability := h.extra.nextCapability + 1} ∧
    Objects.get call k id AtomicImmediate.asyncKey (.object id) 1 =
      some (.normal (.primitive (.flag false)),k) ∧
    Objects.get call k id AtomicImmediate.valueKey (.object id) 1 =
      some (.normal (.primitive (.text (ascii "timed-out"))),k) := by
  have obj := ok.object h proto call
  rw [ok.exact.1] at obj ⊢
  exact obj

end JsProof.Test262.AsyncAtomicFast
