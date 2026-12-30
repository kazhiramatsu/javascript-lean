import Test262CommentUnitsEval
import Test262EvalResultProbe

/-!
Counted-loop derivations retain all successful guard tests, the finite binary64 increment and the final failing test. Their traversal proofs apply at arbitrary indices, without enumerating the 65536 bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentUnits
open JsProof.Values (Text Number)
open JsProof.Objects
open GeneratorMeta (ascii key num str)
open NumericSpaces (Steps)
open UriCodec (hex hex_iff)
open LiteralSpace (isLine line_iff)
open Objects.Assign (bind_some_iff)

def Line (strict : Bool) (q : Digits) :=
  q.Valid ∧ q.rank < 65536 ∧ Slots q ∧
  StringUnits.Invoke (.text (48::120::q.spell)) [q.rank] ∧
  classified q.spell = isLine q.rank ∧
  Ran strict (lineSource q.rank) (key "yy") (answer (classified q.spell)) (cell (classified q.spell))

theorem line_ok {q : Digits} (strict : Bool) (valid : q.Valid) : Line strict q := by
  refine ⟨valid,Digits.limit valid,slots valid,unit valid,lines valid,?_⟩
  rw [lines valid]
  exact line_run strict q.rank

def Block (strict : Bool) (u : Nat) :=
  u < 65536 ∧ StringUnits.Invoke (.code u) [u] ∧
    Ran strict (blockSource u) (key "xx") .undef zero

theorem block_ok (strict : Bool) (small : u < 65536) : Block strict u :=
  ⟨small,.code StringUnits.available small (Objects.Strings.Series.single small),block_run strict u⟩

/-- These binders mirror the four syntactic loops. A digit starts again
at zero every time execution re-enters its surrounding loop body. -/
def Nested (strict : Bool) :=
  Steps (fun a => Steps (fun b => Steps (fun c => Steps
    (fun d => Line strict ⟨a,b,c,d⟩) 16 0) 16 0) 16 0) 16 0

theorem sixteen (row : Nat → Prop) (ok : ∀ i, i < 16 → row i) : Steps row 16 0 :=
  Steps.complete row 0 16 (by decide) (fun i _ => ok i)

theorem nested (strict : Bool) : Nested strict :=
  sixteen _ fun a ha => sixteen _ fun b hb => sixteen _ fun c hc => sixteen _ fun d hd =>
    line_ok (q := ⟨a,b,c,d⟩) strict ⟨ha,hb,hc,hd⟩

theorem Nested.atDigits (walk : Nested strict) (q : Digits) (h : q.Valid) : Line strict q :=
  ((((walk.bounds.2 _ (Nat.zero_le _) h.1).bounds.2 _ (Nat.zero_le _) h.2.1).bounds.2 _
    (Nat.zero_le _) h.2.2.1).bounds.2 _ (Nat.zero_le _) h.2.2.2)

theorem Nested.once (walk : Nested strict) (small : u < 65536) :
    ∃ q : Digits, Line strict q ∧ q.rank = u ∧
      ∀ other : Digits, Line strict other → other.rank = u → other = q := by
  obtain ⟨q,valid,eq,alone⟩ := unique small
  exact ⟨q,walk.atDigits q valid,eq,fun x h => alone x h.1⟩

def Linear (strict : Bool) :=
  (∀ i, i ≤ 65536 →
    (Number.ofNat i).le (.ofNat 65535) = (Number.ofNat i).lt (.ofNat 65536)) ∧
  Steps (Block strict) 65536 0

theorem linear (strict : Bool) : Linear strict :=
  ⟨fun _ h => NumericSpaces.inclusive_test (by decide : 65535+1 ≤ 2^53) h,
    Steps.complete _ 0 65536 (by decide) (fun _ _ => block_ok strict)⟩

theorem Linear.atUnit (walk : Linear strict) (small : u < 65536) : Block strict u :=
  walk.2.bounds.2 u (Nat.zero_le _) small

/-- Project just the tested primary "if" and its nested comparison.
A mismatching operand means the throw would be taken. -/
def mismatch (terminator : Bool) (value : Objects.Value) :=
  if !(EvalResult.strictEqual (.primitive (.flag terminator)) (.primitive (.flag true))) then
    !(EvalResult.strictEqual value zero)
  else !(EvalResult.strictEqual value minusOne)

theorem expected (line : Bool) : mismatch line (cell line) = false := by
  cases line <;> rfl

theorem Line.noThrow (ok : Line strict q) :
    let cross := classified q.spell
    let value := cell cross
    Ran strict (lineSource q.rank) (key "yy") (answer cross) value ∧
    mismatch cross value = false :=
  ⟨ok.2.2.2.2.2,expected _⟩

theorem Block.noThrow (ok : Block strict u) :
    Ran strict (blockSource u) (key "xx") .undef zero ∧
    (!EvalResult.strictEqual zero zero) = false :=
  ⟨ok.2.2,rfl⟩

theorem Nested.writes (walk : Nested strict) (small : u < 65536) :
    (∃ q, Line strict q ∧ q.rank = u ∧
      Ran strict (lineSource q.rank) (key "yy") minusOne minusOne) ↔
      u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 := by
  constructor
  · rintro ⟨q,_,rfl,yes⟩
    exact (changed_iff _ _).mp yes
  · intro h
    obtain ⟨q,seen,eq,_⟩ := walk.once small
    exact ⟨q,seen,eq,by rw [eq];exact (changed_iff _ _).mpr h⟩

inductive Program where
  | line (limit : Nat) (alphabet : Text) (labels : List Text)
  | block (last : Nat)
  deriving Repr, Lean.ToExpr

def marks := [ascii "000A",ascii "000D",ascii "2028",ascii "2029"]

def approved : Program → Bool
  | .line limit abc labels => decide (limit = 16 ∧ abc = alphabet ∧ labels = marks)
  | .block last => decide (last = 65535)

def Observed (strict : Bool) (p : Program) : Prop :=
  approved p = true ∧
  match p with
  | .line limit abc labels =>
    limit = 16 ∧ abc = alphabet ∧ labels = marks ∧ Nested strict ∧
      16*16*16*16 = (65536 : Nat) ∧
      Line strict ⟨15,15,15,15⟩ ∧ cell (classified (digits 65535).spell) = zero
  | .block last =>
    last = 65535 ∧ Linear strict ∧ Block strict 65535

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | line lim abc labels =>
    have acc : lim = 16 ∧ abc = alphabet ∧ labels = marks := of_decide_eq_true ok
    have loop := nested strict
    exact ⟨acc.1,acc.2.1,acc.2.2,loop,rfl,loop.atDigits _ ⟨by decide,by decide,by decide,by decide⟩,rfl⟩
  | block last =>
    have loop := linear strict
    exact ⟨of_decide_eq_true ok,loop,loop.atUnit (by decide)⟩

end JsProof.Test262.CommentUnits
