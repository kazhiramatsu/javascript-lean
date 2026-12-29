import Test262AtomicStoreViewsEffects

/-!
For each constructor, the same values are prepared on its own local heap. Initial bytes may be arbitrary. Final bytes and all valueOf invocations refer to a single serial replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

def run (strict : Bool) (p : Program) : Option Nat := do
  let q ← prepare p.values
  let code ← compile p.loop q
  AtomicViews.run strict (p.target code)

def Runs (strict : Bool) (p : Program) (n : Nat) : Prop :=
  ∃ q code, Prepared p.values q ∧ Assigned p.loop q code ∧ AtomicViews.Runs strict (p.target code) n

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    obtain ⟨q,init,rest⟩ := unpack ok
    obtain ⟨code,steps,done⟩ := unpack rest
    exact ⟨q,code,prepare_iff.mp init,compile_iff.mp steps,AtomicViews.run_iff.mp done⟩
  · rintro ⟨q,code,init,steps,ran⟩
    exact repack (prepare_iff.mpr init) (repack (compile_iff.mpr steps) (AtomicViews.run_iff.mpr ran))

theorem Runs.count (ok : Runs strict p n) : n = p.probes := by
  obtain ⟨_,_,init,steps,ready⟩ := ok
  exact ready.count.trans (AtomicStoreViews.count p init steps)

def Realized (p : Program) (q : List Item) (code : List Instruction) : Prop :=
  ∀ little h, ∃ t log, Visits (p.target code).code little (AtomicViews.kinds p.loop.big) h t ∧
    Replay p q little (AtomicViews.kinds p.loop.big) h [] t log ∧
    (log.filter invoke).length = (AtomicViews.kinds p.loop.big).length * calls q

theorem Runs.realized (ok : Runs strict p n) :
    ∃ q code, Prepared p.values q ∧ Assigned p.loop q code ∧ Realized p q code := by
  obtain ⟨q,code,init,steps,ready⟩ := ok
  refine ⟨q,code,init,steps,?_⟩
  intro little h
  obtain ⟨t,run⟩ := ready.sequence little h
  obtain ⟨log,events,cnt⟩ := replay_visits steps run []
  exact ⟨t,log,run,events,cnt.trans (Nat.zero_add _)⟩

end JsProof.Test262.AtomicStoreViews
