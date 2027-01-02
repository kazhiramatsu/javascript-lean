import FlowStrictCallerRoute

/-!
A successful TypeError assertion requires the real read on the strict
leaf. In particular a normal read of the own name cannot substitute
for it. Successful traces append one accessor event to any preexisting
leaf log and preserve the other properties.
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

open StrictCaller (check throws)
def read (field : Field) : Action :=
  AnnexIteration.read invoke 6 field.key receiver 2

theorem read_eq (a name log field) :
    effect (read field) (realm a (.ordinary name) log) =
      some (StrictCaller.Field.outcome a name log field) := by
  rw [read,AnnexIteration.read_eq];exact StrictCaller.exact_read ..

def run (p : StrictCaller.Program) : Action :=
  insist p.scope (route p.name (read p.field) p.frames)

theorem run_iff {a : Layout} {log : Log} :
    Trace (run p) (realm a (.ordinary p.name) log) .typeError t ↔
      p.admits = true ∧ ∃ k, p.field = .restricted k ∧
        t = realm a (.ordinary p.name) (log ++ [readEvent a k]) := by
  rw [run,StrictCaller.Program.admits,Bool.and_eq_true]
  cases p.scope with
  | false =>
    exact ⟨(fun no => nomatch trace_iff.mp no),(fun no => nomatch no.1.1)⟩
  | true =>
    rw [insist,ite_eq_left rfl,route_iff,Trace,trace_iff,read_eq]
    cases p.field with
    | ownName =>
      constructor
      · rintro ⟨_,bad⟩;cases bad
      · rintro ⟨_,_,bad,_⟩;cases bad
    | restricted k =>
      constructor
      · rintro ⟨allowed,ran⟩
        cases ran; exact ⟨⟨rfl,allowed⟩,k,rfl,rfl⟩
      · rintro ⟨⟨_,allowed⟩,_,same,rfl⟩
        cases same
        exact ⟨allowed,rfl⟩

def Verified (dynamic : Bool) (p : StrictCaller.Program) :=
  p.dynamic = dynamic ∧ ∀ (a : Layout) (log : Log),
    ∃ t, Trace (run p) (realm a (.ordinary p.name) log) .typeError t

theorem check_iff : check dynamic p = true ↔ Verified dynamic p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨allowed,kind⟩,abrupt⟩
    refine ⟨kind,?_⟩
    intro a log
    obtain ⟨k,field,_⟩ := (StrictCaller.throws_iff p.name p.field).mp abrupt a log
    exact ⟨_,run_iff.mpr ⟨allowed,k,field,rfl⟩⟩
  · rintro ⟨kind,all⟩
    obtain ⟨_,ok⟩ := all FunctionAccess.standard []
    obtain ⟨allowed,k,field,_⟩ := run_iff.mp ok
    exact ⟨⟨allowed,kind⟩,by rw [field];rfl⟩

theorem verified (ok : Verified dynamic p) : StrictCaller.Verified dynamic p :=
  StrictCaller.verified (check_iff.mpr ok)

theorem from_parse {ts} (parsed : StrictCaller.parse ts = some p)
    (old : StrictCaller.Verified dynamic p) : Verified dynamic p := by
  apply check_iff.mp
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨(StrictCaller.parsed parsed).2.2,old.host⟩,(StrictCaller.throws_iff ..).mpr old.leaf⟩

end JsProof.Test262.StrictCallerComposition
