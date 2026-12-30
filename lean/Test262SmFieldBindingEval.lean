import Test262SmFieldBindingScope

/-!
A field initializer and its returned arrow are strict. Each direct eval of an admitted identifier enters PerformEval with a complete Script and the same lexical frame. A closed string gate is unsupported and cannot establish a throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open EvalResult (Completion)

def Term.label : Term → Option String
  | .name x => some x
  | .direct code => decode code

def run (e : Term) (s : Frame) := do read s (← e.label)

def engine : EvalResult.Engine String Frame where
  parse input := (decode input).map fun x => .body false x
  eval direct strict x s := do
    guard (direct && strict)
    pure (← read s x,s)

theorem transfer {s x c} (found : read s x = some c) : EvalResult.transfer c = c := by
  unfold read at found
  split at found
  · cases found;rfl
  · split at found
    · cases h : s.phase <;> rw [h] at found <;> cases found <;> rfl
    · cases found

def Direct (s : Frame) (code : Text) (c : EvalResult.Completion) :=
  EvalResult.Performs engine true ⟨true,true⟩ (.primitive (.text code)) s c s

theorem performs {code x s c} (readText : Parsed code x) (hit : read s x = some c) :
    Direct s code c := by
  have parsed : engine.parse code = some (.body false x) := by
    change (decode code).map _ = _
    rw [decode_iff.mpr readText];rfl
  unfold Direct
  rw [← transfer hit]
  apply EvalResult.Performs.complete (text:=code) rfl rfl parsed
  change (do pure (← read s x,s)) = some (c,s)
  rw [hit];rfl

def Resolves (s : Frame) (e : Term) (c : EvalResult.Completion) :=
  match e with
  | .name x => read s x = some c
  | .direct code => ∃ x, Parsed code x ∧ read s x = some c ∧ Direct s code c

theorem run_iff {s e c} : run e s = some c ↔ Resolves s e c := by
  cases e with
  | name => exact Iff.rfl
  | direct code =>
    constructor
    · intro ok
      obtain ⟨x,h,found⟩ := unpack ok
      have source := decode_iff.mp h
      exact ⟨x,source,found,performs source found⟩
    · rintro ⟨_,source,hit,_⟩
      exact repack (decode_iff.mpr source) hit

theorem gated (code : Text) (s : Frame) :
    EvalResult.perform engine false ⟨true,true⟩ (.primitive (.text code)) s = none := rfl

theorem captures {s : Frame} {e x} (text : Term.label e = some x) (bind : s.binding = some x) :
    Resolves s e (.normal (.object s.ctor)) :=
  run_iff.mp (repack text (inner bind .null).1)

end JsProof.Test262.SmFieldBinding
