import FlowTypedArrayBrandScript

/-!
The fresh Script retains its harness alias and all intrinsic methods.
Only completed assertions are counted, including early TypeErrors.
Both strict modes use the original source and cut-based lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


structure File (p : TypedArrayBrands.Program) (es : List Observation) (last : Store) : Prop where
  execution : Trace (program p) {} es last
  count : es.length = (p.filter isObservation).length
  alias : last.lookup "TypedArray" = some (.object abstractId)
  methods : ∀ site key e, resolve site key = some e → last.node e.id = some (.method e)

theorem file_iff : File p es t ↔ Runs {} p es t := by
  constructor
  · exact fun ok => script_iff.mp ok.execution
  · intro ran
    exact ⟨script_iff.mpr ran,ran.event_count,initial_alias _,fun _ _ _ hit => method_node _ hit⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ a b ts body events last, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ File body events last

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedArrayBrands.Pass strict effective := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun ok => ⟨file_iff.mp ok,ok.count,ok.alias,ok.methods⟩,fun done => file_iff.mpr done.1⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := check_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr done⟩

end JsProof.Test262.TypedArrayBrandComposition
