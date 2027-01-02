import FlowGlobalConstructorRun

/-!
Source linkage preserves the original parser and Verified relation.
The executable checker is a sufficient condition. Its explicit byte
limit is stricter than Created, as demonstrated at 4097 bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

open GlobalConstructor (lexAll parse check)

theorem verified {mode : DescriptorScripts.Modes}
    (ok : check mode strings p = true) : Verified strings p :=
  verified_iff.mpr (GlobalConstructor.verified ok)

def boundary : GlobalConstructor.Program := ⟨"ArrayBuffer",true,.decimal 4097,false⟩

theorem outside_check :
    check .both false boundary = false ∧ Verified false boundary := by
  refine ⟨rfl,?_⟩
  intro n
  have binding : Bound false boundary (.buffer false) := ⟨rfl,rfl,rfl,rfl⟩
  have made : Created (.buffer false) [.datum (.number (.ofNat 4097))]
      (.block false (GlobalConstructor.zeros 4097)) :=
    .block (Objects.DataViews.index_natural (by decide))
      (GlobalConstructor.zeroed 4097).1 (GlobalConstructor.zeroed 4097).2
  exact run_iff.mpr ⟨_,binding,.constructs (GlobalConstructor.values (.decimal 4097) n) rfl made⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helper p

theorem pass_iff {strict src} : Pass strings strict src ↔ GlobalConstructor.Pass strings strict src :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => verified_iff

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : GlobalConstructor.Program}
    {m : DescriptorScripts.Modes} {helper : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check m helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

theorem Pass.trace {strict src} (ok : Pass strings strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      ∀ n, Trace (run strings p) n (p.wanted n) (p.finish n) := ok

end JsProof.Test262.GlobalConstructorComposition
