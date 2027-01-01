import FlowClassArrayForwardPublish
import FlowClassOrdinaryLookup
import FlowFrameFile

/-! Resolve the actual array method and callback separately. Parameter
    lookup uses the local environment, while indexed arguments use the
    restored object's current prototype chain and descriptor table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open ArgumentScripts (Frame)
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def field (i : ObjectId) (k : Key) : Code V :=
  .read fun h => insist (i != FrameScripts.global) <|
    (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun
    | none => .done .undef
    | some ⟨_,.data v ..⟩ => .done v
    | some ⟨_,.accessor ..⟩ => .blocked "unmodeled arguments accessor"

theorem field_reads (i k h) : Reads h (field i k) (FrameScripts.read h i k) := by
  rw [field,FrameScripts.read,Reads,effect]
  apply Reads.insist
  have searcher : Reads h (Flow.OrdinaryAccess.lookup i k h.nodes.length) (search h i k h.nodes.length) :=
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..) h
  apply searcher.bind
  rintro (_|⟨_,_|_⟩) <;> rfl

def operand (m : ArgumentScripts.Frame) : Operand → Code V
  | .scalar s => fetch (DescriptorScripts.scalarValue s) .done
  | .parameter id => fetch (DescriptorScripts.lookup m.heap id) .done
  | .outer id => .read fun h => fetch (FrameScripts.lookup h id) .done
  | .argument i => field m.id (Assign.indexKey i)

theorem operand_reads (m x h) : Reads h (operand m x) (x.eval m h) := by
  cases x with
  | scalar | parameter => exact Reads.take _
  | outer => rw [operand,Reads,effect]; exact Reads.take _
  | argument i => exact field_reads m.id (Assign.indexKey i) h

def resolve (fs : Table) (m : ArgumentScripts.Frame) (which : Method) : Code Work :=
  (field ArrayScripts.arrayProto which.key).bind fun fn =>
  Flow.Linear.require (fn = .object which.slot) <|
  match which with
  | .callback method name extra =>
    fetch (fs.find? (fun p => p.1 == name)) fun (_,closure) => .read fun h =>
    fetch (FrameScripts.lookup h name) fun actual =>
    Flow.Linear.require (actual = .object closure.id) <|
    let opt : Code (Option V) := match extra with
      | none => .done none
      | some item => (operand m item).bind fun v => .done (some v)
    opt.bind fun value => insist (method.folds || FrameScripts.supportedThis (value.getD .undef)) <|
      .done (.callback closure method value)
  | .search method needle => (operand m needle).bind fun v => .done (.search method v)

theorem require_reads {A : Type} {p : Prop} [Decidable p] {op : Code A} {h : Realm} {f : Option A}
    (ok : Reads h op f) : Reads h (Flow.Linear.require p op) (do guard p; f) := by
  rw [Reads,Flow.Linear.require_eq,ok]
  cases (guard p : Option Unit) <;> rfl

theorem resolves (fs m which h) : Reads h (resolve fs m which) (which.resolve fs m h) := by
  unfold resolve Method.resolve
  apply (field_reads ArrayScripts.arrayProto which.key h).bind
  intro fn
  apply require_reads
  cases which with
  | search method needle =>
    exact (operand_reads m needle h).map
  | callback method name extra =>
    apply Reads.fetch
    rintro ⟨_,closure⟩
    rw [Reads,effect]
    apply Reads.fetch
    intro actual
    apply require_reads
    cases extra with
    | none =>
      rw [Reads,Flow.Linear.sequence]
      dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
      apply Reads.insist
      rfl
    | some item =>
      dsimp only
      rw [Reads,Flow.Linear.sequence,Flow.Linear.sequence,operand_reads m item h]
      cases item.eval m h with
      | none => rfl
      | some v =>
        dsimp only [effect,Option.map,Option.bind_eq_bind,Option.bind_some]
        apply Reads.insist
        rfl

end JsProof.Test262.ForwardScripts.ForwardFlow
