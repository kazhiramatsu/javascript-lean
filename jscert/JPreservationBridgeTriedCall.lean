import JPreservationBridgeTriedFile
import JPreservationBridgeMutableReceipt

/-!
The outer direct call is the same in both modes. The declaration
environment, writes, and any catch allocation must come from a single
execution. A targeted break skips the final update and guard.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

structure Work (cfg : Input) (strict : Bool) (base : St) (p : Program)
    (file : Prog) (st post : St) : Prop where
  raw : file.val = Series.top strict p.raw
  source : Source .t_prog file.val
  annotated : (Global.prepare file).val = Series.top strict p.code
  steps : ∃ lex frame inner addr n alive update,
    Local.Entry cfg base (Global.entry strict) strict (Global.prepare file).val strict lex frame
      inner addr [p.key] false st ∧
    Finished cfg st inner p post n alive update

structure Receipt (cfg : Input) (strict : Bool) (base : St) (p : Program)
    (src : E .t_string) (file : Prog) (post : St) (out : Out) : Prop where
  parsed : Parsed cfg (Global.entry strict) strict src (Global.prepare file)
  work : ∃ st, Work cfg strict base p file st post
  executed : Execution.Derives cfg (request base (Global.entry strict) src out)
  result : out.val = normalOut post.val (scalar p.prior.value)
  exact : ∀ alt, Execution.Derives cfg (request base (Global.entry strict) src alt) ↔
    alt.val = normalOut post.val (scalar p.prior.value)

theorem Work.call (work : Work cfg strict base p file st post)
    (valid : src.val.ok = true)
    (hint : parseEntry cfg src.val (flag strict) = some (some (Series.top strict p.code))) :
    ∃ out, Receipt cfg strict base p src file post out := by
  obtain ⟨_,_,_,_,_,_,_,entry,finished⟩ := work.steps
  have completed := finished.plan
  have parsed := entry.parsed (src := src) valid (by rw [work.annotated]; exact hint)
  have h := completed.asBlock.effect
  have exit := Direct.scalar_exit (old := some p.prior.value) h.final h.result
  obtain ⟨o,run,seen⟩ := entry.call_exists parsed work.annotated completed exit
  exact ⟨o,parsed,⟨_,work⟩,run,seen,
    fun _ => entry.call_iff parsed work.annotated completed exit⟩


structure Surround (base post : St) (p : Program) : Prop where
  other : ∀ q, q ≠ .string p.word →
    readOwn post.val root.val q = readOwn base.val root.val q
  env : ∀ k, Bound (base.val.atN 1) k →
    getKey (post.val.atN 1) k = getKey (base.val.atN 1) k
  allocation : ∀ i, Allocation base.val i → Allocation post.val (i + p.route.count)

inductive Change (base : St) (p : Program) (post : St) : Bool → Bool → Prop where
  | isolated {n : Nat} :
      FreshEval base (Global.entry true) n →
      FreshEval post (Global.entry true) (n+1+p.route.count) →
      post.val.atN 0 = base.val.atN 0 →
      (∀ q, Bound (base.val.atN 1) q →
        getKey (post.val.atN 1) q = getKey (base.val.atN 1) q) →
      Numeric.LocalAt (inEval (Global.entry true) n) (index n) p.key true post (num p.finalValue) →
      Change base p post true false
  | shared {hit : Bool} :
      (readOwn base.val root.val (.string p.word)).isSome = hit →
      Surround base post p →
      Current post p.word (.primitive (.number p.finalValue)) →
      Change base p post false hit

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
