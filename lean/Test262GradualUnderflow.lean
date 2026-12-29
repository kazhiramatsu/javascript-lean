import Test262GradualUnderflowRead
import Test262NumberGlobalsMemory

/-!
For the source to pass, every permitted RoundMVResult must yield the required operands, both loops must have the indicated operational derivations, and every read and comparison in the supported checks must succeed. The projected Infinity binding is unaffected by the fresh array and local numeric variables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

def check (p : Program) :=
  Equal p.one (.ofNat 1) && Equal p.factor half &&
    Equal p.minimum smallest && Equal p.multiplier twice &&
    Equal p.maximum Decimal.maxValue && Equal p.overflow .posInfinity

structure Inputs (p : Program) : Prop where
  start : RoundMV.Stable p.one (.ofNat 1)
  halfStep : RoundMV.Stable p.factor half
  tiny : RoundMV.Stable p.minimum smallest
  doubling : RoundMV.Stable p.multiplier twice
  greatest : RoundMV.Stable p.maximum Decimal.maxValue
  extra : RoundMV.Stable p.overflow .posInfinity

theorem inputs_iff : check p = true ↔ Inputs p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,equal_iff,equal_iff,equal_iff,
    equal_iff,equal_iff,equal_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · intro ok
    exact ⟨⟨⟨⟨⟨ok.start,ok.halfStep⟩,ok.tiny⟩,ok.doubling⟩,ok.greatest⟩,ok.extra⟩

structure Runs (p : Program) (h : Store) (value : Number) : Prop where
  operands : Inputs p
  fill : Forward 1075 1076 h value
  stop : (Number.ofNat 1076).le (.ofNat 1075) = false
  zero : Reads h 1075 .posZero ∧ Number.posZero.strictEqual (.ofNat 0) = true
  minimum : Reads h 1074 smallest ∧ smallest.strictEqual smallest = true
  verify : Reverse h 1074
  infinity : ∀ call, NumberGlobals.Load call NumberGlobals.initial (.global .infinity)
    (.primitive (.number .posInfinity))
  comparison : Decimal.maxValue.lt Number.posInfinity = true
  overflow : Number.posInfinity.strictEqual Number.posInfinity = true

theorem check_iff {p : Program} :
    check p = true ↔ Runs p terminal Number.posZero :=
  ⟨fun ok => ⟨inputs_iff.mp ok,written,(exit (by decide : 1075+1 ≤ 65536)).2,
    ⟨ready.read (by decide : 1075 < 1076),by kernel_rfl⟩,
    ⟨ready.read (by decide : 1074 < 1076),by kernel_rfl⟩,verified,
    fun call => NumberGlobals.load call (.global .infinity),
    by kernel_rfl,by kernel_rfl⟩,fun ok => inputs_iff.mpr ok.operands⟩

theorem Runs.all_values (ok : Runs p h x) :
    h = terminal ∧ x = Number.posZero ∧
    ∀ j, j < 1076 → Reads h j (sample j) := final_slots ok.fill

theorem Runs.all_digits (ok : Runs p h x) :
    ∀ c, RoundMV.Choice p.maximum.coefficient c →
      ∀ y, RoundMV.rounded p.maximum c y → y = Decimal.maxValue :=
  fun _ choice _ actual => RoundMV.choice_unique ok.operands.greatest choice actual

def Pass (strict : Bool) (src : String) :=
  ∃ ts p h value, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs p h value

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,terminal,.posZero,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,_,_,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,inputs_iff.mpr steps.operands⟩

end JsProof.Test262.GradualUnderflow
