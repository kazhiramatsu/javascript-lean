import FlowStrictCallerRun

/-!
The original parser establishes the dynamic-code admission conditions.
Preserve this boundary in both directions. A purported wrapper relation
on a hand-built AST need not establish that its inner source was ASCII.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StrictCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap ObjectId)
open Values (Text)
open GeneratorMeta (V key)
open FunctionAccess (Store Layout Log invoke realm readEvent receiver)
open StrictCaller (Operation Field Compiled Propagates)
variable {h t : Store} {k : Key} {literal : Bool} {op : Operation} {dynamic : Bool}
  {frames : List StrictCaller.Frame} {name : String} {p : StrictCaller.Program}
variable {child : Action} {reply : Reply} {field : Field}

open StrictCaller (lexAll parse check)

def Pass (dynamic : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll true effective ts ∧ parse ts = some p ∧ Verified dynamic p

theorem pass_iff {src} : Pass dynamic src ↔ StrictCaller.Pass dynamic src := by
  constructor
  · rintro ⟨ts,p,read,parsed,ok⟩; exact ⟨ts,p,read,parsed,verified ok⟩
  · rintro ⟨ts,p,read,parsed,ok⟩; exact ⟨ts,p,read,parsed,from_parse parsed ok⟩

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : StrictCaller.Program}
    {dynamic : Bool} (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (accepted : check dynamic p = true) : Pass dynamic (script true src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex true,read,check_iff.mp accepted⟩

theorem replay {src} (ok : Pass dynamic src) :
    ∃ ts p, LexedWith lexAll true src ts ∧ parse ts = some p ∧ check dynamic p = true := by
  obtain ⟨ts,p,read,parsed,run⟩ := ok
  exact ⟨ts,p,read,parsed,check_iff.mpr run⟩

theorem Pass.trace {src} (ok : Pass dynamic src) :
    ∃ ts p, LexedWith lexAll true src ts ∧ parse ts = some p ∧
      p.dynamic = dynamic ∧ Propagates p.name p.frames ∧
      ∀ (a : Layout) (log : Log), ∃ k, p.field = .restricted k ∧
        Trace (run p) (realm a (.ordinary p.name) log) .typeError
          (realm a (.ordinary p.name) (log ++ [readEvent a k])) := by
  obtain ⟨ts,p,read,parsed,ran⟩ := ok
  refine ⟨ts,p,read,parsed,ran.1,(verified ran).chain,?_⟩
  intro a log
  obtain ⟨t,ok⟩ := ran.2 a log
  obtain ⟨_,k,same,rfl⟩ := run_iff.mp ok
  exact ⟨k,same,ok⟩

end JsProof.Test262.StrictCallerComposition
