import Test262UsingOrderStart
import Test262UsingOrderRead
import Test262Reflexivity

/-!
The same receiver delivered to the disposer is pushed through the array-edit transition. Compare each requested identity against its actual post-cleanup index and, when present, the fresh array's resulting length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

def literal (n : String) (which : Family) : ResourceEffect.Op :=
  let code : ResourceEffect.Code := ⟨decide (which = .async),.push .self none⟩
  .variableDef n (.init (.fresh ⟨none,[.method which code]⟩))

def Program.variables (p : Program) : List ResourceEffect.Op :=
  List.append [.variableDef "disposed" .array,literal "resource1" p.first,
    literal "resource2" p.second] (p.third.toList.map (literal "resource3"))

def Program.checks (p : Program) : List ResourceEffect.Op :=
  let len : List ResourceEffect.Op := p.lengthCheck.toList.map fun n =>
    .same (.constant (num n)) (.read "disposed" [key "length"])
  List.append len (p.pairs.map fun entry =>
    .same (.read "disposed" [Assign.indexKey entry.1]) (.read entry.2 []))

def closing (p : Program) (f : Frame) :=
  UsingRun.leave (ResourceEffect.hooks f.env) f (hint p.async) p.names (.ok .undef)

def observe (p : Program) : Option World := do
  let f ← begin p.async p.variables
  let pair ← closing p f
  let .ok .undef := pair.1 | none
  let h := pair.2
  let t ← ResourceEffect.run p.checks {f with heap:=h}
  return t.heap

def verify (a : Bool) (p : Program) : Bool :=
  decide (p.async = a) && !p.pairs.isEmpty && (observe p).any (success a)

structure Passed (a : Bool) (p : Program) : Prop where
  family : p.async = a
  observed : p.pairs ≠ []
  calls : ∃ f h t, Created p.async p.variables f ∧
    UsingRun.Exited (ResourceEffect.hooks f.env) f (hint p.async) p.names
      (.ok .undef) (.ok .undef,h) ∧
    ResourceEffect.Trace p.checks {f with heap:=h} t ∧ Succeeded a t.heap

theorem verified {a p} (ok : verify a p = true) : Passed a p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,?_,?_⟩
  · intro h; have fail := ok.1.2; rw [h] at fail;cases fail
  · have done := ok.2
    cases got : observe p with
    | none => rw [got] at done; cases done
    | some heap =>
      rw [got] at done
      obtain ⟨f,vars,rest⟩ := unpack got
      obtain ⟨⟨r,h⟩,exit,rest⟩ := unpack rest
      cases r with
      | error => cases rest
      | ok v =>
        cases v with
        | primitive d =>
          cases d <;> try cases rest;done
          obtain ⟨t,reads,last⟩ := unpack rest
          cases last
          exact ⟨f,_,t,created vars,UsingRun.exited exit,ResourceEffect.executed reads,succeeded done⟩
        | _ => cases rest


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.UsingOrder
