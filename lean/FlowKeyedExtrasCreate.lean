import FlowKeyedRequestFile
import FlowLinearAsk
import Test262KeyedExtras

/-!
Dynamic creation accepts only the checked empty function and the
host's approval for that exact request. A bound constant allocates
a target, looks up the receiver, then allocates a separate wrapper.
The receiver and method are resolved before either argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedExtrasComposition
open Values Objects Flow.Linear KeyedExtras
open GeneratorMeta (V key guarded unpack repack)
open KeyedRequest (State Cmd)
open KeyedTable (Leaf)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {host : Host} {site : Site} {ctor : Creation}
  {fn : V} {code rest : List KeyedExtras.Action} {p : KeyedExtras.Program}
  {use : Use} {strict : Bool}


open KeyedRequestComposition (closure closure_eq leaf leaf_eq site_eq)

abbrev Plan := Code KeyedRequest.State

def make (host : Host) : Creation → Plan V
  | .generated => insist (host [] [] false) <|
    match Heritage.describe .function .absent with
    | some (.ok .emptyFunction) => closure (constant .undef)
    | _ => .blocked "unexpected dynamic function"
  | .bound name d =>
    (closure (constant d)).bind fun _ => .read fun t =>
      fetch (ObjectBox.lookup t.data.heap name) fun _ => closure (constant d)

theorem make_eq (host : Host) (ctor : Creation) (s : KeyedRequest.State) :
    effect (make host ctor) s = KeyedExtras.make host s ctor := by
  cases ctor with
  | generated =>
    rw [make,KeyedExtras.make]
    cases host [] [] false <;> rfl
  | bound name d =>
    rw [make,Flow.Linear.sequence,closure_eq,KeyedExtras.make]
    dsimp only [Bind.bind,Option.bind]
    rw [effect]
    exact lookup_eq fun _ => closure_eq ..

theorem created : Trace (make host ctor) s fn t ↔ Created host s ctor fn t := by
  rw [Trace,trace_iff,make_eq,make_iff]

theorem denied (no : host [] [] false = false) :
    ¬ Trace (make host .generated) s fn t := by
  rw [Trace,trace_iff,make_eq,KeyedExtras.denied no];intro bad;cases bad

def invoke (host : Host) (p : Site) : Plan Unit :=
  .read fun s =>
  fetch (KeyedTable.bound s.data p.owner) fun i =>
  ask (KeyedRequestComposition.site s.data i .computed) fun a =>
  (leaf p.keyExpr).bind fun k =>
  (make host p.callback).bind fun fn =>
  (KeyedInsertion.invoke KeyedRequest.methods KeyedRequestComposition.invoke
    ⟨a.owner,.computed,.object i,k,fn⟩).bind fun result =>
  insist (decide (result.2 = .normal (.primitive p.expected))) (.done ())

theorem invoke_eq (host : Host) (p : Site) (s : KeyedRequest.State) :
    store (invoke host p) s = KeyedExtras.invoke host s p := by
  rw [invoke,store_read,KeyedExtras.invoke]
  apply store_lookup;intro i
  rw [store,ask_eq,site_eq]
  cases KeyedInsert.select s.data i .computed with
  | none => rfl
  | some a =>
    dsimp only [Bind.bind,Option.bind]
    change store _ s = _
    apply store_on (leaf_eq ..);intro k t
    apply store_on (make_eq ..);intro fn z
    rw [store_bind,KeyedInsertion.invoke_eq KeyedRequestComposition.invokes]
    cases Keyed.Insert.run KeyedRequest.methods z
        ⟨a.owner,.computed,.object i,k,fn⟩ with
    | none => rfl
    | some result =>
      dsimp only [Bind.bind,Option.bind,Option.map,KeyedInsertion.splitResult]
      cases decide (result.result = .normal (.primitive p.expected)) <;> rfl

theorem invoked : Trace (invoke host site) s () t ↔ Invoked host s site t := by
  rw [Trace,store_trace,invoke_eq]
  refine ⟨invoke_sound,?_⟩
  rintro ⟨_,_,_,_,_,_,_,owner,got,k,built,ran,_,eq,rfl⟩
  refine repack (KeyedTable.bound_iff.mpr owner)
    (repack (KeyedInsert.select_iff.mpr got)
      (repack k (repack (make_iff.mpr built) (repack (Keyed.Insert.run_iff.mpr ran) ?_))))
  rw [decide_eq_true eq];rfl

end JsProof.Test262.KeyedExtrasComposition
