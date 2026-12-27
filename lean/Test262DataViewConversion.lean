import Test262DataViewConversionRead
import Test262DataViewConversionRows

/-! Complete Script verification relative to a checked, source-bound
byteConversionValues helper. A successful execution records every
callback, caught conversion failure and checked readback. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConversion
open Objects DataViews
open ByteConversions (Table Column)

variable {p : Program} {s : Site} {t : Table} {i : Nat} {xs : Column}
    {mem next final : Bytes} {id : ObjectId} {pos : Nat}

def Outside (p : Program) (s : Site) (id : ObjectId) (pos : Nat) : Prop :=
  id ≠ s.buffer ∨ p.mode.format.width ≤ pos

theorem Stored.outside (ok : Stored p s x y mem next) (out : Outside p s id pos) :
    next id pos = mem id pos := by
  obtain ⟨w,write,_,_,frame,_⟩ := ok.effect
  apply frame.outside
  rw [(Access.updated write).2.1]
  change id ≠ s.buffer ∨ pos < 0 ∨ 0 + p.mode.format.width ≤ pos
  rw [Nat.zero_add]
  exact out.imp_right Or.inr

-- Each full-span readback is independent of the incoming byte pattern.
-- The choice of permitted NaN payload may vary between iterations.
theorem Stored.anyPrior (ok : Stored p s x y mem next) :
    ∃ w, (s.access p (some x)).update = some w ∧ w.Valid ∧
      ∀ prior pick, Admits pick [w] →
        p.mode.format.decode ((s.access p none).span.read
          (w.span.write (pick w) prior)) = .primitive y := by
  obtain ⟨w,write,valid,_,_,checked⟩ := ok.effect
  have same : (s.access p none).span = w.span := (Access.updated write).2.1.symm
  refine ⟨w,write,valid,?_⟩
  intro prior pick allowed
  have base := checked pick allowed
  rw [same,(w.span.stores (pick w) mem).recovered] at base
  rw [same,(w.span.stores (pick w) prior).recovered,base]

theorem Tested.outside (ok : Tested p s t i x mem next) (out : Outside p s id pos) :
    next id pos = mem id pos := by
  cases ok with
  | numeric _ _ _ effect => exact effect.outside out
  | missing | fractional => rfl
  | integral _ _ _ _ effect => exact effect.outside out

theorem Walk.outside (ok : Walk p s t i xs mem final) (out : Outside p s id pos) :
    final id pos = mem id pos := by
  induction ok with
  | nil => rfl
  | cons _ _ checked _ ih => exact ih.trans (checked.outside out)

theorem Walk.unique (ok : Walk p s t i xs mem final)
    (other : Walk p s t i xs mem next) : final = next := by
  induction ok with
  | nil => cases other;rfl
  | cons _ step _ _ ih =>
    cases other with
    | cons _ step' _ rest =>
      cases Option.some.inj (step.symm.trans step')
      exact ih rest

structure Verified (p : Program) (t : Table) (s : Site) (final : Bytes) : Prop where
  helper : ByteConversions.Valid t
  ready : Ready p s
  walk : Walk p s t 0 t.values zeros final

theorem verified_iff (valid : ByteConversions.Valid t) :
    check p = true ↔ ∃ s final, Verified p t s final := by
  rw [check_iff]
  constructor
  · rintro ⟨s,ok⟩
    obtain ⟨last,walk⟩ := ok.all valid zeros
    exact ⟨s,last,valid,ok,walk⟩
  · rintro ⟨s,_,ok⟩;exact ⟨s,ok.ready⟩

theorem Verified.executed (ok : Verified p t s final) :
    ArrayCallback.Executes (DenseForEach.ops (body p s t))
      (DenseForEach.heap 0 t.values zeros true) DenseForEach.request
      ⟨.normal .undef,DenseForEach.heap 56 [] final,DenseForEach.events 0 t.values⟩ := by
  have run := ok.walk.executed ok.helper
  rw [ok.helper.length] at run
  exact run

theorem Verified.count (ok : Verified p t s final) :
    (DenseForEach.events 0 t.values).length = 56 :=
  DenseForEach.count.trans ok.helper.length

theorem Verified.zero (ok : Verified p t s final) (out : Outside p s id pos) :
    final id pos = 0 :=
  ok.walk.outside out

theorem Verified.unique (ok : Verified p t s final) (other : Verified p t s' next) :
    s = s' ∧ final = next := by
  have first := start_iff.mpr ok.ready.toStarted
  have second := start_iff.mpr other.ready.toStarted
  cases Option.some.inj (first.symm.trans second)
  exact ⟨rfl,ok.walk.unique other.walk⟩

def Pass (helper : String) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t s final, ByteConversions.Parsed helper t ∧
    LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p t s final

theorem pass_cut {helper src header body a b : String} {ts : Lex.Tokens} {program : Program}
    (harness : ∃ t, ByteConversions.Parsed helper t ∧ ByteConversions.Valid t)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) := by
  obtain ⟨t,source,valid⟩ := harness
  obtain ⟨s,last,run⟩ := (verified_iff valid).mp ok
  exact ⟨a,b,ts,program,t,s,last,source,lexedWith _ bind comment tokens strict,parsed,run⟩

end JsProof.Test262.DataViewConversion
