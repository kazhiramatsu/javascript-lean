import Test262LexicalDynamicRun
import Test262AsyncFromSyncSyntax

/-!
The source of an eval or Function body is the decoded outer literal. Re-scan that UTF-16 sequence as a complete ASCII Script with one restricted statement. Match the raw, unescaped directive at the start of that nested source. A quoted or escaped lookalike never establishes an early error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalDynamic
open Values
open GeneratorMeta (ascii unpack)
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take)

def exactDirective (s : Text) : Bool :=
  decide (s.take 13 = ascii "'use strict';") || decide (s.take 13 = ascii "\"use strict\";")

theorem directive_iff {s} : exactDirective s = true ↔
    s.take 13 = ascii "'use strict';" ∨ s.take 13 = ascii "\"use strict\";" := by
  rw [exactDirective,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]

def statement : Tokens → Option Statement
  | [⟨.word "var",_⟩,⟨.word name,_⟩,⟨.semi,_⟩] => do
    pure (.bare (← Restricted.read name))
  | [⟨.word name,_⟩,⟨.eq,_⟩,⟨.number n,_⟩,⟨.semi,_⟩] => do
    pure (.assign (← Restricted.read name) n)
  | _ => none

def skipDirective (strict : Bool) (ts : Tokens) : Option Tokens :=
  if strict then take [.str (ascii "use strict"),.semi] ts else some ts

def payload (s : Text) (ts : Tokens) : Option Body := do
  let strict := exactDirective s
  let rest ← skipDirective strict ts
  pure ⟨strict,← statement rest⟩

def inner (s : Text) : Option Body := do
  guard (s.all (fun u => u < 128 && u != 47))
  guard ((ScopeEval.Inner.code s).map Char.toNat = s)
  let ts ← Runtime.Lex.scan false (s.length+1) false (ScopeEval.Inner.code s)
  payload s ts

def Parsed (s : Text) (b : Body) :=
  s.all (fun u => u < 128 && u != 47) = true ∧
  (ScopeEval.Inner.code s).map Char.toNat = s ∧
  ∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code s) ts ∧ payload s ts = some b

theorem parsed {s b} (ok : inner s = some b) : Parsed s b := by
  obtain ⟨_,ascii,ok⟩ := unpack ok
  obtain ⟨_,roundtrip,ok⟩ := unpack ok
  obtain ⟨ts,scanned,ok⟩ := unpack ok
  exact ⟨ScopeEval.allowed ascii,ScopeEval.allowed roundtrip,ts,
    Runtime.Lex.scan_sound scanned,ok⟩

theorem directive {s b} (read : inner s = some b) :
    b.directive = true ↔
      s.take 13 = ascii "'use strict';" ∨ s.take 13 = ascii "\"use strict\";" := by
  obtain ⟨_,_,_,_,h⟩ := parsed read
  unfold payload at h
  dsimp only at h
  obtain ⟨_,_,h⟩ := unpack h
  obtain ⟨_,_,h⟩ := unpack h
  cases h
  exact directive_iff

theorem exact_error {s b} (read : inner s = some b) (caller state)
    (caught : perform false caller b state = some (.syntaxError,state)) :
    s.take 13 = ascii "'use strict';" ∨ s.take 13 = ascii "\"use strict\";" := by
  apply (directive read).mp
  rcases perform_iff.mp caught with ⟨err,_,_⟩ | ⟨_,_,_,_,_,bad,_⟩
  · rcases (early_iff ..).mp err with own|⟨impossible,_⟩
    · exact own
    · cases impossible
  · cases bad

def dynamic (s : Text) : Option Body := do
  let ([],body) := GeneratorMeta.Dynamic.partition [s] | none
  inner body

theorem dynamic_iff {s b} : dynamic s = some b ↔ inner s = some b := Iff.rfl

end JsProof.Test262.LexicalDynamic
