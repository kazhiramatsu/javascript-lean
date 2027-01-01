import FlowClassScopeState

/-!
The fresh constructor identity is the brand. Gather all declarations
into the new lexical scope before visiting the first entry, so a closure
created early can resolve a private name declared later.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

def privateMethod (p : Plan) (e : Entry) (fn : FunctionBody)
    (slot : ObjectId → Slot) : InitStep Plan :=
  (instantiate fn).bind fun fid =>
  .done (p.change e.isStatic fun side => {side with methods := side.methods ++ [(e.name,slot fid)]})

def publicMethod (p : Plan) (e : Entry) (body : Access) (getter : Bool) : InitStep Plan :=
  (inStore (ClassFlow.allocate none)).bind fun fid =>
  let target := if e.isStatic then p.ctor else p.proto
  let desc := if getter then Descriptor.accessor (some fid) none false true
              else .data (.object fid) true false true
  (inStore (ClassFlow.commit (fun h => define h target e.name desc) ())).bind fun _ =>
  .read fun s => .write {s with gates := (fid,⟨p.env,body⟩)::s.gates} (.done p)

def add (p : Plan) (e : Entry) : InitStep Plan :=
  match e.code with
  | .hidden (.field d) => .done (p.field e (.data d))
  | .hidden (.callable v) => .done (p.field e (.function v))
  | .hidden (.method out) => privateMethod p e (.literal out) Slot.method
  | .hidden (.getter out) => privateMethod p e (.literal out) Slot.getter
  | .hidden (.setter ret) => privateMethod p e (.setter ret) Slot.setter
  | .gate body getter => publicMethod p e body getter

variable {s t : State} {p q : Plan} {entry : Entry}

theorem private_method {fn : FunctionBody} {slot : ObjectId → Slot} :
    Runs initMachine (privateMethod p entry fn slot) s q t ↔
      some (p.method s entry fn slot) = some (q,t) := by
  rw [privateMethod,allocate_bind,Runs.done_iff,Option.some.injEq,ClassFlow.pair_iff]
  rfl

theorem allocate_gate {k : ObjectId → InitStep Plan} :
    Runs initMachine ((inStore (ClassFlow.allocate none)).bind k) s q t ↔
      Runs initMachine (k (s.heap.allocate {}).1) {s with heap := (s.heap.allocate {}).2} q t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨fid,u,first,rest⟩
    obtain ⟨h,allocated,rfl⟩ := in_store.mp first
    have eq : s.heap.allocate {} = (fid,h) := Option.some.inj (Runs.action_iff.mp allocated)
    obtain ⟨rfl,rfl⟩ := ClassFlow.pair_iff.mp eq
    exact rest
  · exact fun ok => ⟨_,_,in_store.mpr ⟨_,Runs.action_iff.mpr rfl,rfl⟩,ok⟩

theorem commit_gate {k : Unit → InitStep Plan} {f : Store → Option Store} :
    Runs initMachine ((inStore (ClassFlow.commit f ())).bind k) s q t ↔
      ∃ h, f s.heap = some h ∧ Runs initMachine (k ()) {s with heap := h} q t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨h,put,rfl⟩ := in_store.mp first
    rw [ClassFlow.commit_iff] at put
    obtain ⟨u,ok,same⟩ := splitBind put
    cases same
    exact ⟨_,ok,rest⟩
  · rintro ⟨h,ok,rest⟩
    refine ⟨(),_,in_store.mpr ⟨h,?_,rfl⟩,rest⟩
    rw [ClassFlow.commit_iff]
    dsimp only
    rw [ok]
    rfl

theorem add_iff :
    Runs initMachine (add p entry) s q t ↔ p.add s entry = some (q,t) := by
  dsimp only [add,Plan.add]
  cases entry.code with
  | hidden hidden =>
    cases hidden with
    | field | callable => exact Implements.done _
    | method | getter | setter => exact private_method
  | gate body getter =>
    dsimp only
    rw [publicMethod,allocate_gate,commit_gate]
    dsimp only
    constructor
    · rintro ⟨h,ok,last⟩
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at last
      obtain ⟨rfl,rfl⟩ := last
      rw [ok]; rfl
    · intro ok
      obtain ⟨h,put,same⟩ := splitBind ok
      cases same
      exact ⟨h,put,.read (.write .done)⟩

def layout (p : Plan) : List Entry → InitStep Plan
  | [] => .done p
  | e::rest => (add p e).bind fun q => layout q rest

theorem layout_iff {entries : List Entry} :
    Runs initMachine (layout p entries) s q t ↔ p.build s entries = some (q,t) := by
  induction entries generalizing p s with
  | nil => exact Implements.done _
  | cons e entries ih =>
    rw [layout,Plan.build,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,rest⟩
      rw [add_iff.mp first]
      exact ih.mp rest
    · intro ok
      obtain ⟨⟨p,u⟩,first,rest⟩ := splitBind ok
      exact ⟨_,_,add_iff.mpr first,ih.mpr rest⟩

def beginClass (outer : List Scope) (es : List Entry) : InitStep Plan :=
  (inStore (ClassFlow.connect none)).bind fun l =>
    layout {ctor := l.ctor,proto := l.proto,env := ⟨l.ctor,es⟩::outer} es

theorem begin_class {outer : List Scope} {es : List Entry} :
    Runs initMachine (beginClass outer es) s q t ↔ plan s outer es = some (q,t) := by
  rw [beginClass,plan,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨h,init,rfl⟩ := in_store.mp first
    have linked := (ClassFlow.connect_iff _).mp init
    dsimp only at linked
    rw [linked]
    exact layout_iff.mp rest
  · intro ok
    obtain ⟨⟨l,h⟩,linked,built⟩ := splitBind ok
    exact ⟨l,_,in_store.mpr ⟨h,(ClassFlow.connect_iff _).mpr linked,rfl⟩,layout_iff.mpr built⟩

end JsProof.Test262.Classes.ScopeFlow
