import JSourceGetOnlyHeap

/-! Each checked line has a derivable normal value. Every derivation
    for that property read, including one with a different output witness,
    must leave the same heap and return exactly that value. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion)
variable {p : Setup} {a : Assertion} {x : Datum} {d : Option Descriptor}

theorem UniqueGet.line (frame : StringReplay.Frame p st l)
    (line : StringReplay.Line p st l a word x d)
    (gate : StringReplay.lineGate p a = true) (cfg : Input) (cx : E .t_execution_ctx) :
    UniqueGet.Exact cfg st cx l word d (.primitive x) := by
  rw [StringReplay.lineGate,line.key] at gate
  have valid := StringReplay.word ((Bool.and_eq_true ..).mp gate).1
  have layout : StringOwn.Layout st l (StringReplay.ordinary p) Restore.sampleClass.val
      (StringReplay.methods p.text) p.text :=
    ⟨frame.ready,rfl,rfl,frame.created.valid,frame.created.size⟩
  refine UniqueGet.upgrade layout valid ?_ ?_ (DataGet.line frame line cfg cx)
  · intro _
    rw [StringReplay.ordinary]
    cases p.write with
    | none => rfl
    | some pair => cases pair; rfl
  · rcases line.kind with ⟨_,seen⟩ | ⟨_,_,rfl⟩
    · cases seen.yields with
      | absent => exact .none
      | unit => exact .data
    exact .data

def UniqueGet.Sequence (cfg : Input) (cx : E .t_execution_ctx) (p : StringReplay.Program) :=
  ∃ st l, StringReplay.Frame p.setup st l ∧
    ∀ (i : Nat) a, p.tests[i]? = some a →
      ByteIndex.Checked p.setup a ∧ ∃ word x d,
      StringReplay.Line p.setup st l a word x d ∧ UniqueGet.Exact cfg st cx l word d (.primitive x)

theorem UniqueGet.sequence {program : StringReplay.Program} {helpers : Bool}
    (run : StringReplay.Ran helpers program) (cfg : Input) (cx : E .t_execution_ctx) :
    UniqueGet.Sequence cfg cx program := by
  obtain ⟨st,l,frame,steps⟩ := StringReplay.at_index run
  refine ⟨st,l,frame,fun i a hit => ?_⟩
  obtain ⟨checked,word,x,d,line⟩ := steps i a hit
  have gates : program.tests.all (StringReplay.lineGate program.setup) = true :=
    ((Bool.and_eq_true ..).mp run.covered).2
  have gate := List.all_eq_true.mp gates a (List.mem_of_getElem? hit)
  exact ⟨checked,word,x,d,line,UniqueGet.line frame line gate cfg cx⟩

open DataViewNumericScan (lexCut)

theorem UniqueGet.replay {helpers strict : Bool} {powers : List (Nat × Nat)} {source : String}
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringReplay.Pass helpers powers strict source ↔
    ∃ a b ts p, LexedWith (lexCut a b) strict source ts ∧
      StringExotic.parse ts = some p ∧ StringExotic.operands p = powers ∧
      StringReplay.Ran helpers p ∧ UniqueGet.Sequence cfg cx p := by
  constructor
  · rintro ⟨a,b,ts,p,lex,read,args,run⟩
    exact ⟨a,b,ts,p,lex,read,args,run,UniqueGet.sequence run cfg cx⟩
  rintro ⟨a,b,ts,p,lex,read,args,run,_⟩
  exact ⟨a,b,ts,p,lex,read,args,run⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.line
#print axioms JsProof.JSCert.Source.UniqueGet.sequence
#print axioms JsProof.JSCert.Source.UniqueGet.replay
