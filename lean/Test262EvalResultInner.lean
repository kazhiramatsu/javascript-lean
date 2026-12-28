import Test262EvalResultControl
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Nested Script parsing after UTF-16 decoding. The inner grammar contains one statement and no strict directive. A single string literal only returns a value. Our only admitted update is ++x when its old value is the Number 1. Sloppy eval vars on an empty realm are deletable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalResult
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)

open AsyncFromSync (take tight finish textToken numberToken)
open AnnexEval (Reader)

namespace Inner

def slot : Reader Slot
  | ⟨.word "x",_⟩ :: ts => some (.varX,ts)
  | ⟨.word "y",_⟩ :: ts => some (.varY,ts)
  | _ => none

def control : Reader Control
  | ⟨.semi,_⟩ :: ts => some (.blank,ts)
  | ⟨.lc,_⟩ :: ts => do pure (.block,← take [.rc] ts)
  | ⟨.word "if",_⟩ :: ts => do pure (.choose,← take [.lp,.word "false",.rp,.semi] ts)
  | ⟨.word "while",_⟩ :: ts => do pure (.loop,← take [.lp,.word "false",.rp,.semi] ts)
  | ⟨.word "do",_⟩ :: ts => do
    pure (.once,← finish (← take [.semi,.word "while",.lp,.word "false",.rp] ts))
  | ⟨.word "for",_⟩ :: ts => do
    pure (.forLoop,← take [.lp,.word "false",.semi,.word "false",.semi,.word "false",.rp,.semi] ts)
  | ⟨.word "switch",_⟩ :: ts => do pure (.switch,← take [.lp,.number 1,.rp,.lc,.rc] ts)
  | _ => none

def variableExpr : Reader Code := fun ts => do
  let (x,ts) ← slot ts
  match ts with
  | ⟨.eq,_⟩ :: ⟨.number n,_⟩ :: ts => pure (.store x n,← finish ts)
  | ⟨.eq,_⟩ :: ts => do
    let (y,ts) ← slot ts
    pure (.copy x y,← finish ts)
  | ts => pure (.lookup x,← finish ts)

def read : Reader Code
  | ⟨.word "var",_⟩ :: ts => do
    let (n,ts) ← numberToken (← take [.word "x",.eq] ts)
    pure (.declare n,← finish ts)
  | ⟨.word "throw",_⟩ :: ts => do
    let (n,ts) ← numberToken (← tight ts)
    pure (.raise n,← finish ts)
  | ⟨.number n,_⟩ :: ts => do pure (.literal n,← finish ts)
  | ⟨.str s,_⟩ :: ts => do
    guard (s ≠ ascii "use strict")
    pure (.quoted s,← finish ts)
  | ⟨.increment,_⟩ :: ts => do
    let (x,ts) ← slot ts
    pure (.increment x,← finish ts)
  | ts => (do let (p,t) ← control ts; pure (.flow p,t)) <|> variableExpr ts

def decode (text : Text) : Option (Decoded Code) := do
  let p ← AnnexConflict.textArgument read [text]
  pure (.body false p)

theorem decoded {text d} (ok : decode text = some d) :
    ∃ p, d = .body false p ∧ AnnexConflict.Decoded read [text] p := by
  obtain ⟨q,h,ok⟩ := unpack ok
  cases ok
  exact ⟨q,rfl,AnnexConflict.text_sound h⟩

end Inner

def write (s : State) (x : Slot) (value : V) : Option (Completion × State) := do
  pure (.normal value,← s.assign x value)

def evaluate (_direct strict : Bool) (p : Code) (s : State) : Option (Completion × State) := do
  match p with
  | .flow k => pure (k.raw,s)
  | .declare n =>
    if strict then
      let localVars ← (State.mk {} []).declare .varX false
      let _ ← localVars.assign .varX (num n)
      pure (.empty,s)
    else
      let declared ← s.declare .varX true
      pure (.empty,← declared.assign .varX (num n))
  | .lookup x => pure (.normal (← s.read x),s)
  | .store x n => write s x (num n)
  | .copy x y => write s x (← s.read y)
  | .increment x =>
    let v ← s.read x
    guard (v = num 1)
    write s x (num 2)
  | .literal n => pure (.normal (num n),s)
  | .quoted text => pure (.normal (.primitive (.text text)),s)
  | .raise n => pure (.thrown (num n),s)

def engine : Engine Code State := ⟨Inner.decode,evaluate⟩

theorem increment_exact :
    Compound.ArithmeticNumber.sum (.ofNat 1) (.ofNat 1) = some (.ofNat 2) := by kernel_rfl

theorem incremented {s : State} (site : Site) {x : Slot} {e c}
    (had : s.global.own x.key = some (.data (num 1) true e c)) :
    ∃ t, evaluate site.direct (site.strict false) (.increment x) s = some (.normal (num 2),t) ∧
      t.global.own x.key = some (.data (num 2) true e c) ∧ t.objects = s.objects := by
  obtain ⟨t,ok,h,still,_⟩ := assign_exact had (num 2)
  have val : s.read x = some (num 1) := by rw [State.read,had]; rfl
  refine ⟨t,?_,h,still⟩
  exact repack val (repack (show _ = some () from rfl) (repack ok rfl))

theorem privateVar (direct : Bool) (n : Nat) (s : State) :
    evaluate direct true (.declare n) s = some (.empty,s) := rfl

theorem freshVar (direct : Bool) (n : Nat) :
    ∃ s, evaluate direct false (.declare n) {} = some (.empty,s) ∧
      s.global.own Slot.varX.key = some (.data (num n) true true true) :=
  ⟨_,rfl,rfl⟩

end JsProof.Test262.EvalResult
