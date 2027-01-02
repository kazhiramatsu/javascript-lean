import FlowFunctionAccessRun

/-!
Preserve the original mode and source authentication, including inner
Function bodies. The observed access and the resulting heap are VM
traces for every accessor layout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAccessComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Key Heap Calls)
open GeneratorMeta (V key flag num)
open FunctionAccess (Mode Layout Store Field Subject Log Test Query realm property
  receiver invoke readEvent writeEvent outcome)
open AnnexIteration (fire models read_eq)
variable {A B S : Type} {h t u : Store} {k : Field} {a : Layout} {f : Subject}
  {log : Log} {x : V} {p : FunctionAccess.Program} {m : Mode} {strict : Bool}

open FunctionAccess (lex read Linked linked check admits)

theorem check_iff (allowed : admits m p = true) (inMode : m.includes strict = true) :
    check p = true ↔ Observed strict p :=
  (FunctionAccess.check_iff allowed inMode).trans observed_iff.symm

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ Observed strict p

theorem pass_iff {src} : Pass m strict src ↔ FunctionAccess.Pass m strict src := by
  constructor
  · rintro ⟨mode,ts,p,input,parsed,ok⟩; exact ⟨mode,ts,p,input,parsed,observed_iff.mp ok⟩
  · rintro ⟨mode,ts,p,input,parsed,ok⟩; exact ⟨mode,ts,p,input,parsed,observed_iff.mpr ok⟩

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) :=
  ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff (linked parsed).allowed mode).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := FunctionAccess.replay (pass_iff.mp ok)

theorem Pass.trace {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Linked m ts p ∧ Observed strict p := by
  obtain ⟨_,ts,p,input,parsed,result⟩ := ok
  exact ⟨ts,p,input,linked parsed,result⟩

end JsProof.Test262.FunctionAccessComposition
