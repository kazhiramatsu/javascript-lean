import FlowKeyedExtrasActions
import FlowKeyedWalkLive
import FlowKeyedProbeSeries

/-!
Walk all live entries in insertion order. The actual stack produced
by the callback drives the pop observations. A prefix of pops leaves
its unobserved suffix intact.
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


variable {os more : List Observation} {es last : Stack} {o : Observation}

def push : KeyedWalk.Handler Stack Unit :=
  fun entry => .read fun es => .write (entry::es) (.done none)

theorem pushed : KeyedWalk.Models push KeyedExtras.push := fun _ _ => rfl

def collect (xs : Keyed.Table) :=
  KeyedWalk.walk (readRows xs) push (1 + (Keyed.elements xs).length) 0

theorem collect_eq (xs : Keyed.Table) :
    effect (collect xs) [] = some ((Keyed.elements xs,none),(Keyed.elements xs).reverse) := by
  let r : Keyed.History Stack Unit := ⟨Keyed.elements xs,none,(Keyed.elements xs).reverse⟩
  exact trace_iff.mp ((KeyedWalk.walk_iff (r := r) pushed).mpr ⟨collected xs,Nat.le_refl _⟩)

def pop (s : KeyedRequest.State) (o : Observation) : Code Stack Unit :=
  .read fun
    | [] => .blocked "pop requires another observed entry"
    | e::tail =>
      Flow.Linear.require (expected s o.expectedValue = some e.value) <|
      Flow.Linear.require (expected s o.expectedKey = some e.key) <|
        .write tail (.done ())

theorem pop_iff : Trace (pop s o) es () last ↔
    ∃ e : Keyed.Entry, es = e::last ∧
      expected s o.expectedValue = some e.value ∧ expected s o.expectedKey = some e.key := by
  rw [Trace,Flow.VM.execution_iff,pop,Flow.Runs.read_iff]
  cases es with
  | nil =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,bad,_⟩;cases bad
  | cons e rest =>
    dsimp only
    rw [require_iff,require_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
    constructor
    · rintro ⟨a,b,_,rfl⟩;exact ⟨e,rfl,a,b⟩
    · rintro ⟨_,eq,a,b⟩;cases eq;exact ⟨a,b,rfl,rfl⟩

def pops (s : KeyedRequest.State) := KeyedSchedule.schedule (pop s)

theorem pops_iff :
    (∃ last, Trace (pops s os) es () last) ↔ Popped s os es := by
  constructor
  · rintro ⟨t,done⟩
    induction os generalizing es with
    | nil => exact .nil
    | cons a rest ih =>
      change Trace ((pop s a).bind fun _ => pops s rest) es () t at done
      obtain ⟨⟨⟩,_,first,rest⟩ := KeyedSchedule.joined.mp done
      obtain ⟨_,rfl,v,k⟩ := pop_iff.mp first
      exact .more v k (ih rest)
  · intro ok
    induction ok with
    | nil => exact ⟨_,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩
    | @more rest entries o e v k _ ih =>
      obtain ⟨t,done⟩ := ih
      refine ⟨t,?_⟩
      change Trace ((pop s o).bind fun _ => pops s rest) (e::entries) () t
      exact KeyedSchedule.joined.mpr ⟨(),_,pop_iff.mpr ⟨e,rfl,v,k⟩,done⟩

theorem pops_append :
    Trace (pops s (os ++ more)) es () last ↔
      ∃ mid, Trace (pops s os) es () mid ∧ Trace (pops s more) mid () last :=
  KeyedSchedule.append

theorem pops_eq (s : KeyedRequest.State) (os : List Observation) (es : Stack) :
    Query.eval (KeyedProbe.discard es (pops s os)) = guard (agree s os es) := by
  apply KeyedProbe.equal
  rw [KeyedProbe.done_iff,pops_iff,← agree_iff]
  cases agree s os es with
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false => constructor <;> intro bad <;> cases bad

def inspect (s : KeyedRequest.State) (p : Order) : Query.Op Unit :=
  insist (unbound s p) <|
  fetch (KeyedTable.bound s.data p.owner) fun i =>
  fetch (s.data.table i) fun
    | ⟨.map,xs⟩ =>
      (KeyedTableComposition.expect s.data.heap i (key "forEach") (.object methodId)).bind fun _ =>
      (isolate [] (collect xs)).bind fun (_,es) => KeyedProbe.discard es (pops s p.pops)
    | _ => .blocked "missing Map"

def order (p : Order) : Query.Op Unit :=
  (isolate start (KeyedRequestComposition.scriptPlan p.setup)).bind fun (_,s) => inspect s p

theorem order_eq (p : Order) : Query.eval (order p) = KeyedExtras.order p := by
  rw [order,Query.bind,Query.run,store_effect,KeyedRequestComposition.run_eq,KeyedExtras.order]
  cases KeyedRequest.execute start p.setup with
  | none => rfl
  | some s =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [inspect,Query.test]
    apply continue_eq;intro _
    rw [Query.lookup]
    apply continue_eq;intro i
    rw [Query.lookup]
    apply continue_eq;rintro ⟨b,xs⟩
    cases b with
    | map =>
      dsimp only
      rw [Query.bind,KeyedTableComposition.expect_eq]
      apply continue_eq;intro _
      rw [Query.bind,Query.run,collect_eq]
      exact pops_eq ..
    | _ => rfl

end JsProof.Test262.KeyedExtrasComposition
