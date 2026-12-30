import Test262SmGeneratorJobStep
import Test262AsyncFromSyncSyntax

/-!
Closed Script, strict or sloppy, with arbitrary string literals. The first assertion runs synchronously and the second runs exactly two jobs later. The final child must observe success with no unhandled rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorJob
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto
  generatorCtor generatorProto generatorBase)
open AsyncGeneratorBrand (Phase Slots)

def ticks : Nat → State → Option State
  | 0,s => some s
  | n+1,s => tick s >>= ticks n

theorem exactly_two (x expected : Text) (n : Nat) :
    (∃ s, ticks n (before x expected) = some s ∧ s.checked ≠ none) ↔ n = 2 := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨s,ran,hit⟩
      cases ran
      exact False.elim (hit rfl)
    · intro bad; cases bad
  | succ n =>
    rw [ticks,(resumed x expected).1]
    change (∃ s, ticks n (between x expected) = some s ∧ s.checked ≠ none) ↔ _
    cases n with
    | zero =>
      constructor
      · rintro ⟨s,ran,hit⟩
        cases ran
        exact False.elim (hit rfl)
      · intro bad; cases bad
    | succ n =>
      rw [ticks,(compared x expected).1]
      change (∃ s, ticks n (finalState x expected) = some s ∧ s.checked ≠ none) ↔ _
      cases n with
      | zero => exact ⟨fun _ => rfl,fun _ => ⟨_,rfl,fun bad => by cases bad⟩⟩
      | succ n =>
        rw [ticks,(compared x expected).2.2.2.2]
        constructor
        · rintro ⟨_,bad,_⟩; cases bad
        · intro bad; cases bad

structure Program where
  value : Text
  test : Bool
  expected : Text
  deriving Lean.ToExpr

def approved (p : Program) := p.test && Text.equal p.expected p.value

structure Runs (p : Program) : Prop where
  created : Ready
  instanceOf : literal.2.instanceTest (.object declaration.1) constructor = some p.test
  fields : Reads p.value
  primed : request p.value = some (sleeping p.value)
  attached : subscribe (sleeping p.value) p.expected = some (before p.value p.expected)
  childPending : (before p.value p.expected).table.lookup 2 = some (.pending [])
  done : ticks 2 (before p.value p.expected) = some (finalState p.value p.expected)
  checked : (finalState p.value p.expected).checked = some true
  child : (finalState p.value p.expected).table.lookup 2 = some (.settled (.fulfilled (.scalar .undef)))
  clean : (finalState p.value p.expected).table.unhandled = []
  idle : tick (finalState p.value p.expected) = none

theorem approved_iff : approved p = true ↔ Runs p := by
  obtain ⟨x,t,e⟩ := p
  change (t && Text.equal e x) = true ↔ _
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨rfl,ok⟩
    have made := suspended x e
    have result := compared x e
    refine ⟨ready,ready.tested,fields x,made.1,made.2.2.1,made.2.2.2.2.2.1,?_,?_,?_,?_,result.2.2.2.2⟩
    · rw [ticks,(resumed x e).1]
      change ticks 1 (between x e) = _
      rw [ticks,result.1]
      rfl
    · rw [result.2.1,ok]
    · rw [result.2.2.1,ok]; rfl
    · rw [unhandled,ok]; rfl
  · intro result
    refine ⟨Option.some.inj (result.instanceOf.symm.trans ready.tested),?_⟩
    exact Option.some.inj ((compared x e).2.1.symm.trans result.checked)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken booleanToken)

def lex := AsyncFromSync.lexAll

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "async"] ts
  let ts ← take [.word "function",.star,.word "f",.lp,.rp,.lc,.word "return"] (← tight ts)
  let (x,ts) ← textToken (← tight ts)
  let ts ← take [.semi,.rc,.word "var",.word "AsyncGenerator",.eq,.lp,.word "async"] ts
  let ts ← take [.word "function",.star,.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "f",.word "instanceof",
    .word "AsyncGenerator",.comma] (← tight ts)
  let (t,ts) ← booleanToken ts
  let ts ← take [.rp,.semi,.word "f",.lp,.rp,.dot,.word "next",.lp,.rp,.dot,.word "then",
    .lp,.word "v"] ts
  let ts ← take [.arrow,.lc,.word "assert",.dot,.word "sameValue",.lp] (← tight ts)
  let (e,ts) ← textToken ts
  let [] ← take [.comma,.word "v",.dot,.word "value",.rp,.semi,.rc,.rp,.semi] ts | none
  return ⟨x,t,e⟩
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmGeneratorJob
