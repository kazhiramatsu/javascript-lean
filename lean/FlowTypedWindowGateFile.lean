import FlowTypedWindowLookup
import Test262TypedWindowGate

/-! Even an empty window must run conversion. A thrown value or
TypeError excludes every normal span and any subsequent constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowGateComposition
open TypedWindow (Event Memory Setup initial ops op firstId secondId)
open TypedWindowGate
open TypedWindowComposition (find find_iff Inherited Across across_iff issue issue_iff)
open TypedRangeComposition (sequence_iff)
open TypedSetGateComposition (Initialized initialized_iff)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
variable {p : TypedWindowGate.Program} {stop : Bool} {c : Cause}

def Rejected (w : Witness) (m : Method) (stop : Bool) (c : Cause) :=
  Trace (issue c.setup w (request m stop c)) initial (expected c).1 (expected c).2

theorem rejected_iff : Rejected w m stop c ↔ Failed w m stop c := by
  rw [Rejected,issue_iff]
  exact ⟨fun run => ⟨run,no_window run,fresh_error _⟩,fun ok => ok.exact⟩

theorem excludes (run : Rejected w m stop c) (span : Span) (u : Memory) :
    ¬ Trace (issue c.setup w (request m stop c)) initial (.normal span) u :=
  fun ok => (rejected_iff.mp run).abrupt span u (issue_iff.mp ok)

theorem ordered_calls (run : Rejected w m stop c)
    {v : Objects.Completion Span}
    (other : Trace (issue c.setup w (request m stop c)) initial v h) :
    h.extra.reverse =
      match c with
      | .symbol => []
      | .valueOf => [(6,.object firstId,[])]
      | .toString => [(1,.object secondId,[]),(7,.object secondId,[])] := by
  have eq := (Objects.TypedArrays.Window.prepared_iff.mpr (issue_iff.mp other)).symm.trans
    (Objects.TypedArrays.Window.prepared_iff.mpr (rejected_iff.mp run).exact)
  have same := (Prod.mk.inj (Option.some.inj eq)).2
  apply Eq.trans (congrArg (fun s : Memory => s.extra.reverse) same)
  cases c <;> rfl

def Conditions (p : TypedWindowGate.Program) (e : Element) (f : Factory) :=
  Inherited (p.input.sample.request.layout e f) (op p.method) ∧
    Initialized p.input.sample e f ∧
    ∀ c ∈ p.steps, Rejected (original p.input e f) p.method p.stop c

theorem visit_iff :
    (Trace (find e (op p.method)) () () () ∧ Conditions p e f) ↔ Visit p e f := by
  constructor
  · rintro ⟨found,entry,init,all⟩
    exact ⟨find_iff.mp ⟨found,entry⟩,initialized_iff.mp init,
      sequence_iff.mpr (fun c m => rejected_iff.mp (all c m))⟩
  · intro ok
    obtain ⟨found,entry⟩ := find_iff.mpr ok.lookup
    exact ⟨found,entry,initialized_iff.mpr ok.build,
      fun c m => rejected_iff.mpr (sequence_iff.mp ok.run c m)⟩

def Checked (p : TypedWindowGate.Program) :=
  Across p.family (fun e _ => find e (op p.method)) (Conditions p)

theorem checked_iff : Checked p ↔ Passed p := across_iff (goal:=Visit p) fun _ _ => visit_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedWindowGate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedWindowGate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWindowGateComposition
