import Test262Reflexivity
import Test262IntlEmptyOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlEmptyOptions.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.EmptyOptions

example (h : Heap Unit) (call : Calls Unit) (k : Key) :
    Get call (fresh h) h.nodes.length k (.object h.nodes.length) 2 (.normal .undef,fresh h) :=
  missed call h k

example : (target Poison.nested.names).own (Intl.Options.field "style") =
    some (.accessor (some 15) none false false) := by kernel_rfl

example : (bag (ascii "arab")).own (Intl.Options.field "numberingSystem") =
    some (.fresh (Intl.Options.Record.string (ascii "arab"))) := Object.own_put _ _ _

example : (bag (ascii "arab")).own (Intl.Options.field "currency") = none := by kernel_rfl

example (c : Calls Unit) :
    let h := Heap.mk [{},plain] ()
    let k := Intl.Options.field "year"
    let v := Owner.dateTime.replacement
    Get c (put h {} k v) 1 k (.object 1) 2 (.normal v,put h {} k v) := (absentYear c).2.1

def accepts (profile : Profile) (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any (verify profile)
  | _ => false

def test (value : String) :=
  "let defaultSensitivity=new Intl.Collator('en').resolvedOptions().sensitivity;" ++
  "Object.prototype.sensitivity=" ++ value ++ ";let collator=new Intl.Collator('en');" ++
  "assert.sameValue(collator.resolvedOptions().sensitivity,defaultSensitivity);"
example : accepts .plain (test "'base'") = true := by kernel_rfl
example : accepts .plain (test "'accent'") = false := by kernel_rfl
example : accepts .year (test "'base'") = false := by kernel_rfl

def lex (s : String) :=
  match lexAll s with
  | .ok ts => ts
  | _ => []

example : (Read.decl (.fields .relative) "style"
    (lex "style:{get(){throw new Error('boom');}},")).isSome = true := by kernel_rfl
example : (Read.decl (.fields .relative) "style"
    (lex "style:{get(){throw/*\n*/new Error('boom');}},")).isSome = false := by kernel_rfl
example : lex "...args" = [⟨Read.spread,false⟩,⟨.word "args",false⟩] := by kernel_rfl
example : (PromiseMethod.take [Read.spread] (lex ". . . args")).isSome = false := by kernel_rfl
example : verify .plural .plural = true := rfl
example : verify .plain .plural = false := rfl
example : verify .year (.compare .dateTime) = true := rfl

#print axioms JsProof.Test262.IntlEmptyOptions.passBoth
#print axioms JsProof.Objects.Intl.EmptyOptions.absentYear
end JsProof.Test262.IntlEmptyOptions.Checks
