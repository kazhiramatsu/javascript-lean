import FlowDataViewDirectStatement
import FlowClassEvents

/-!
The script starts with the direct-construction realm and no prior
events. A split at any statement threads both the scope and tables
and preserves the whole event list, including caught exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewDirectComposition
open Objects Objects.DataViews Flow.Linear DataViewDirect
open DataViewRange (State)
open DataViewBytes (World Offset)
open DataViewFlow (Trace)
open DataViewBytesComposition (inside inside_eq)
open TypedArrayBrands (V)
variable {h t u : World} {r : Request} {args : Operands} {item : Statement} {event : Event}
  {xs ys p : DataViewDirect.Program} {log : List Event} {strict : Bool}


def program := Flow.Events.compile statement

theorem split_program :
    Trace (program (xs ++ ys)) h log t ↔
      ∃ a m b, Trace (program xs) h a m ∧ Trace (program ys) m b t ∧ log = a ++ b :=
  Flow.Events.trace_append

theorem program_iff :
    Trace (program p) h log t ↔ DataViewDirect.Runs h p log t := by
  rw [Trace,program,Flow.VM.execution_iff]
  induction p generalizing h log with
  | nil =>
    constructor
    · intro done; cases done;exact .nil
    · intro done; cases done;exact .done
  | cons item rest ih =>
    rw [Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,first,tail,rfl⟩
      exact .cons (statement_iff.mp (Flow.VM.execution_iff.mpr first)) (ih.mp tail)
    · intro ok
      cases ok with
      | cons first tail =>
        exact ⟨_,_,_,Flow.VM.execution_iff.mp (statement_iff.mpr first),ih.mpr tail,rfl⟩

theorem unique {log' : List Event}
    (one : Trace (program p) h log t) (two : Trace (program p) h log' u) :
    log = log' ∧ t = u := (program_iff.mp one).unique (program_iff.mp two)

theorem each (ok : Trace (program p) h log t) {i : Nat} (hit : entry p i = some item) :
    ∃ b e a, entry log i = some e ∧ Trace (statement item) b e a := by
  obtain ⟨_,_,_,atIndex,done⟩ := (program_iff.mp ok).each hit
  exact ⟨_,_,_,atIndex,statement_iff.mpr done⟩

def File (p : DataViewDirect.Program) : Prop :=
  p.any observes = true ∧ ∃ log t, Trace (program p) initial log t

theorem file_iff : File p ↔ Verified p := by
  constructor
  · rintro ⟨seen,_,_,done⟩
    exact ⟨seen,_,_,program_iff.mp done⟩
  · rintro ⟨seen,_,_,done⟩
    exact ⟨seen,_,_,program_iff.mpr done⟩

theorem check_iff : DataViewDirect.check p = true ↔ File p := verified_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ DataViewDirect.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,lexed,read,done⟩
    exact ⟨a,b,ts,p,lexed,read,file_iff.mp done⟩
  · rintro ⟨a,b,ts,p,lexed,read,done⟩
    exact ⟨a,b,ts,p,lexed,read,file_iff.mpr done⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (ok : DataViewDirect.check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,p,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.DataViewDirectComposition
