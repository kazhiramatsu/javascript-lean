import JModelArraySegment
import JModelPipeline

/-!
A checked script supplies a concrete machine trace as well as a proof
of the relational observations. A pre-existing proof of the relational
judgment alone need not identify a run of its partial checker.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArraySegment
open Test262
variable {W Q R S T P : Type} {sys : Flow.System W Q R} {s : W}
  {lexer : String → JsProof.Result T} {parser : T → Option P}
  {mode : Bool} {src : String} {ts : T} {p : P}

/-- A bound run includes the seed heap and the complete result heap.
Readers and consumers can select either observation without rerunning
the checker or choosing a different parse. -/
def Replay (entry : Option S) (x : Part S) : Prop :=
  ∃ h z, entry = some h ∧ Trace x h z ∧ x.seen h z

theorem checked {entry : Option S} {x : Part S} {z : S}
    (ok : (entry >>= x.run) = some z) : Replay entry x := by
  obtain ⟨h,found,tr⟩ := (launched (x := x)).mpr ok
  exact ⟨h,z,found,tr,tr.retains⟩

theorem checked_at {h z : S} {x : Part S} (ok : x.run h = some z) :
    Replay (some h) x :=
  ⟨h,z,rfl,trace_iff.mpr ok,x.reports ok⟩

/-- Transfer either a forward proof from the executable checker or a
relational proof through the same file reader. The AST equality lets
a continuation retain the original program, including all call sites. -/
theorem read_exact {fact : P → Prop}
    (lexed : LexedWith lexer mode src ts) (parsed : parser ts = some p) (ok : fact p) :
    Accepted sys s lexer parser mode src (fun q => q = p ∧ fact q) :=
  accepted_iff.mpr ⟨ts,p,lexed,parsed,rfl,ok⟩

theorem replay_file {entry : P → Option S} {code : P → Part S} {valid : P → Bool}
    (from_check : ∀ q, valid q = true → Replay (entry q) (code q))
    (lexed : LexedWith lexer mode src ts) (parsed : parser ts = some p)
    (ok : valid p = true) :
    Accepted sys s lexer parser mode src
      (fun q => q = p ∧ valid q = true ∧ Replay (entry q) (code q)) :=
  read_exact (fact := fun q => valid q = true ∧ Replay (entry q) (code q))
    lexed parsed ⟨ok,from_check p ok⟩

end JsProof.JSCert.Registered.ArraySegment
