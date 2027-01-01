import JSourceGetMissing
import JSourceReplay

/-! Every line of the existing source-bound StringExotic bridge.
    On this projection the prototype really is null. The assigned
    own value is read in the post-write heap. -/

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

theorem DataGet.null_frame (frame : StringReplay.Frame p st l) :
    holds (F.object_proto_3 st l (F.value_prim_1 F.null_0)) := by
  apply DataGet.edge frame.ready
  rw [StringReplay.ordinary]
  cases p.write with
  | none => rfl
  | some pair => cases pair; rfl

theorem DataGet.line (frame : StringReplay.Frame p st l)
    (line : StringReplay.Line p st l a word x d) (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Read cfg st cx l word d (.primitive x) := by
  rcases line.kind with ⟨_,seen⟩ | ⟨_,_,rfl⟩
  · cases seen.yields with
    | absent =>
      exact DataGet.absent (DataGet.string frame.ready)
        (DataGet.null_frame frame) line.post cfg cx
    | unit u =>
      exact DataGet.from_own frame.ready
        (v:=.primitive (.text [u])) (w:=false) (e:=true) (f:=false) line.post cfg cx
  exact DataGet.from_own frame.ready (v:=.primitive x) (w:=true) (e:=true) (f:=true)
    line.post cfg cx

def DataGet.Sequence (cfg : Input) (cx : E .t_execution_ctx) (p : StringReplay.Program) :=
  ∃ st l, StringReplay.Frame p.setup st l ∧
    ∀ (i : Nat) a, p.tests[i]? = some a →
      ByteIndex.Checked p.setup a ∧ ∃ word x d,
      StringReplay.Line p.setup st l a word x d ∧ DataGet.Read cfg st cx l word d (.primitive x)

theorem DataGet.sequence {program : StringReplay.Program} {helpers : Bool}
    (run : StringReplay.Ran helpers program) (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Sequence cfg cx program := by
  obtain ⟨st,l,frame,steps⟩ := StringReplay.at_index run
  refine ⟨st,l,frame,fun i a hit => ?_⟩
  obtain ⟨checked,word,x,d,line⟩ := steps i a hit
  exact ⟨checked,word,x,d,line,DataGet.line frame line cfg cx⟩

open DataViewNumericScan (lexCut)

theorem DataGet.replay {helpers strict : Bool} {powers : List (Nat × Nat)} {source : String}
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringReplay.Pass helpers powers strict source ↔
    ∃ a b ts p, LexedWith (lexCut a b) strict source ts ∧
      StringExotic.parse ts = some p ∧ StringExotic.operands p = powers ∧
      StringReplay.Ran helpers p ∧ DataGet.Sequence cfg cx p := by
  constructor
  · rintro ⟨a,b,ts,p,lex,read,args,run⟩
    exact ⟨a,b,ts,p,lex,read,args,run,DataGet.sequence run cfg cx⟩
  rintro ⟨a,b,ts,p,lex,read,args,run,_⟩
  exact ⟨a,b,ts,p,lex,read,args,run⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.null_frame
#print axioms JsProof.JSCert.Source.DataGet.line
#print axioms JsProof.JSCert.Source.DataGet.sequence
#print axioms JsProof.JSCert.Source.DataGet.replay
