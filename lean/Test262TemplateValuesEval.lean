import Test262TemplateValuesCalls
import Test262EvalScopesFrame

/-!
The direct eval example converts the supplied UTF-16 source back to
bytes only after verifying a lossless BMP roundtrip. Direct execution
requires the intrinsic global binding and permits only a standalone
no-substitution template without other statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

namespace Eval
open EvalScopes (State global evaluator lookupValue lookupValue_iff)

def asString (s : Text) := String.ofList (s.map Char.ofNat)

def contents (s : Text) : Option Text := do
  guard (s.all (fun n => n < 65536))
  guard ((s.map Char.ofNat).map Char.toNat = s)
  let .ok ts := lex (asString s) | none
  let (v,[]) ← Read.simple ts | none
  pure v

def Parsed (s value : Text) :=
  Text.Valid s ∧ (s.map Char.ofNat).map Char.toNat = s ∧
    ∃ ts, lex (asString s) = .ok ts ∧ Read.simple ts = some (value,[])

theorem parsed {s v} (ok : contents s = some v) : Parsed s v := by
  obtain ⟨_,units,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  split at ok
  · rename_i ts scan
    obtain ⟨⟨a,t⟩,text,ok⟩ := unpack ok
    cases t with
    | nil =>
      cases ok
      exact ⟨valid_text (allowed units),allowed same,ts,scan,text⟩
    | cons => cases ok
  · cases ok

def engine : EvalResult.Engine Text State where
  parse := fun text => do pure (.body false (← contents text))
  eval := fun direct _ v s =>
    let entered := s.enter 1 direct
    some (.normal (.primitive (.text v)),{s with heap := entered.heap})

def initial := EvalScopes.initial [] []

theorem resolved (strict : Bool) :
    EvalScopes.Resolved initial strict "eval" global evaluator initial.heap := by
  apply lookupValue_iff.mp
  cases strict <;> rfl

theorem performs (strict : Bool) (s v : Text) :
    contents s = some v ↔ EvalResult.Performs engine true ⟨strict,true⟩
      (.primitive (.text s)) initial (.normal (.primitive (.text v))) initial := by
  rw [← EvalResult.perform_iff]
  cases read : contents s with
  | none =>
    constructor
    · intro impossible; cases impossible
    · intro ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨_,parsed,_⟩ := unpack ok
      obtain ⟨_,seen,_⟩ := unpack parsed
      rw [read] at seen
      cases seen
  | some a =>
    constructor
    · intro ok
      cases ok
      exact repack (permit rfl) (repack (show engine.parse s = some (.body false v)
        from repack read rfl) rfl)
    · intro ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨_,parsed,step⟩ := unpack ok
      obtain ⟨_,seen,parsed⟩ := unpack parsed
      cases Option.some.inj (read.symm.trans seen)
      cases parsed; cases step
      rfl

end Eval

end JsProof.Test262.TemplateValues
