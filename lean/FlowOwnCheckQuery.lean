import FlowOwnCheckState

/-!
Resolve the receiver and, for direct calls, the actual builtin method.
Validate a borrowed or static call against the receiver-independent
grammar before evaluating its argument. The shared query then handles
the opposite evaluation orders and returns the exact completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

def permit (q : Query) (recv : V) (s : State) : Option Unit :=
  match q.site with
  | .direct => method s recv q.api
  | .borrowed => guard (q.api != .hasOwn)
  | .staticCall => guard (q.api = .hasOwn)

theorem split_inputs : q.inputs s = (do
    let recv ← q.receiver.eval s
    let _ ← permit q recv s
    let arg ← readAtom s none [] q.input
    return (recv,arg)) := by
  obtain ⟨_,site,_,_⟩ := q
  cases site <;> rfl

def inputs (q : Query) : Op (V × V) :=
  (fetch (fun s => q.receiver.eval s)).bind fun recv =>
    seq (fetch (permit q recv)) ((fetch (fun s => readAtom s none [] q.input)).bind
      fun arg => .done (recv,arg))

theorem inputs_iff {pair : V × V} :
    Runs sys (inputs q) s pair t ↔ q.inputs s = some pair ∧ s = t := by
  rw [inputs,fetched,split_inputs]
  constructor
  · rintro ⟨recv,got,rest⟩
    obtain ⟨_,gate,tail⟩ := seq_iff.mp rest
    obtain ⟨allowed,rfl⟩ := fetch_iff.mp gate
    obtain ⟨arg,seen,last⟩ := fetched.mp tail
    cases last
    refine ⟨?_,rfl⟩
    rw [got]
    change ((permit q recv s).bind fun _ => (readAtom s none [] q.input).bind fun a =>
      some (recv,a)) = _
    rw [allowed,seen]
    rfl
  · rintro ⟨ok,rfl⟩
    obtain ⟨recv,got,more⟩ := unpack ok
    obtain ⟨⟨⟩,gate,tail⟩ := unpack more
    obtain ⟨arg,seen,last⟩ := unpack tail
    cases last
    exact ⟨_,got,seq_iff.mpr ⟨_,fetch_iff.mpr ⟨gate,rfl⟩,fetched.mpr ⟨_,seen,.done⟩⟩⟩

def query (q : Query) : Op (Objects.Completion V) :=
  (inputs q).bind fun pair =>
    OwnProbeComposition.invoke ops toPrimitive visible q.api pair.1 pair.2

theorem query_iff {out : Objects.Completion V} :
    Runs sys (query q) s out t ↔ q.Checked s (out,t) := by
  rw [query,Runs.bind_iff]
  constructor
  · rintro ⟨⟨recv,arg⟩,_,first,last⟩
    obtain ⟨seen,rfl⟩ := inputs_iff.mp first
    exact ⟨recv,arg,seen,OwnProbeComposition.invoke_iff.mp last⟩
  · rintro ⟨recv,arg,seen,called⟩
    exact ⟨(recv,arg),_,inputs_iff.mpr ⟨seen,rfl⟩,OwnProbeComposition.invoke_iff.mpr called⟩

theorem query_trace {out : Objects.Completion V} :
    Trace (query q) s out t ↔ q.run s = some (out,t) :=
  trace_iff.trans (query_iff.trans Query.run_iff.symm)

theorem query_exclusive {out other : Objects.Completion V}
    (left : Trace (query q) s out t) (right : Trace (query q) s other u) :
    out = other ∧ t = u := IntrinsicPlans.unique left right

end JsProof.Test262.OwnCheckComposition
