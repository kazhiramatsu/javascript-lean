import FlowTemporalMonthScope

/-!
The three scripts use different sets of global var declarations. Each
declaration receives the environment returned by the preceding one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


open Flow.Counter (edit edit_iff see see_iff)

def declareVar (strict : Bool) (k : Key) : Flow.Counter.Code Env Unit :=
  edit fun env => env.declare (.script strict) k .variable

def declarations (strict : Bool) (p : TemporalMonth.Program) : Flow.Counter.Code Env Unit :=
  match p.source with
  | .entries => Flow.Counter.seq (declareVar strict year) <|
      Flow.Counter.seq (declareVar strict days) (declareVar strict month)
  | .computed => declareVar strict month
  | .condition .. => Flow.Counter.seq (declareVar strict year) (declareVar strict month)

theorem declarations_run (h : Declarations strict p e f) :
    Flow.Counter.Trace (declarations strict p) e () f := by
  unfold declarations
  cases h with
  | entries src y a m =>
    rw [src]
    exact Flow.Counter.seq_iff.mpr ⟨_,edit_iff.mpr y,
      Flow.Counter.seq_iff.mpr ⟨_,edit_iff.mpr a,edit_iff.mpr m⟩⟩
  | computed src m =>
    rw [src]
    exact edit_iff.mpr m
  | simple src y m =>
    rw [src]
    exact Flow.Counter.seq_iff.mpr ⟨_,edit_iff.mpr y,edit_iff.mpr m⟩

def globals (strict : Bool) (p : TemporalMonth.Program) (id : Nat) (data : Tables) :
    Flow.Counter.Code Env Unit :=
  Flow.Counter.seq (edit fun env => scope p id data env.target) <|
    Flow.Counter.seq (see strict (key "calendar") (str p.calendar.name)) <|
      Flow.Counter.seq (see strict (key "options") (.object id)) (declarations strict p)

theorem initialized (ok : Bounds p)
    (step : Trace (setup r p call) (w.push (options r) none) tables t)
    (decl : Declarations strict p (reserved p o w.heap.nodes.length) e) :
    Flow.Counter.Trace (globals strict p w.heap.nodes.length tables) ⟨o,[]⟩ () e := by
  have reads := (fixed p w.heap.nodes.length o strict).1
  exact Flow.Counter.seq_iff.mpr ⟨_,edit_iff.mpr (scope_created ok step o),
    Flow.Counter.seq_iff.mpr ⟨_,see_iff.mpr ⟨reads.1,rfl⟩,
      Flow.Counter.seq_iff.mpr ⟨_,see_iff.mpr ⟨reads.2.1,rfl⟩,declarations_run decl⟩⟩⟩

theorem no_global_year (fresh : New o)
    (decl : Declarations strict p (reserved p o i) e)
    (state : EndState strict p r e w f t) (src : p.source = .computed) :
    f.target.own year = none := by
  rw [state.lexical src]
  cases decl with
  | entries a _ _ _ | simple a _ _ => rw [src] at a; contradiction
  | computed _ init =>
    obtain ⟨_,target,miss,_⟩ := fixed p i o strict
    have clear : (reserved p o i).target.own month = none := by rw [target];exact fresh.2.1
    have ext : (reserved p o i).target.extensible = true := by rw [target];exact fresh.1
    rw [Declare,TopLevel.declare_script miss clear ext] at init
    cases init
    rw [TopLevel.globalWrite]
    exact (Object.own_put_other _ (by decide : year ≠ month) _).trans
      (show (reserved p o i).target.own year = none by rw [target];exact fresh.2.2.1)

end JsProof.Test262.TemporalMonthComposition
