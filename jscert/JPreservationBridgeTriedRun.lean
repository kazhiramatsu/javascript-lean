import JPreservationBridgeTriedBody

/-!
Both kinds of binding reuse the same loop proof. The first conditional
must inspect the original zero, the second must inspect one, and the
result in ES5 is the saved literal irrespective of the transfer path.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


open Posted (Jump)
open Total.Heap
variable {n : Nat}

theorem Program.entries (p : Program) (bridge : Projects (Execution.Derives cfg))
    {labs : Switch.Labels} (labels : Source (.seq .t_label) labs.val) :
    Series.Entries (p.items labs.val) := by
  obtain ⟨source,typed⟩ := p.shape bridge
  let stmt : Stmt := ⟨p.body,typed⟩
  have loop := (Numeric.loopCode labs p.label p.named 2 stmt).property
  rw [Numeric.loopCode_eq labels.clean source p.named] at loop
  exact Series.Entries.nil.push (Numeric.rounds_source labels source p.named) loop

theorem object_alloc {addr name} (f : Property.Frame st mid addr name)
    (h : Allocation st.val n) : Allocation mid.val n := by
  obtain ⟨m,final⟩ := f.state.allocation
  obtain ⟨_,_,x⟩ := h.layout
  obtain ⟨_,_,y⟩ := final.layout
  have eq := f.supply
  rw [x,y] at eq
  have same : m = n := index_inj.mp eq
  exact same ▸ final

def Program.finalValue (p : Program) := Values.Number.ofNat (Numeric.finalNat p.again)

structure Finished (cfg : Input) (st : St) (cx : Ctx) (p : Program)
    (post : St) (n : Nat) (alive : St → T → Prop) (frame : St → St → Prop) : Prop where
  history : ∃ before after, frame st before ∧ Extension before after n p.route.count ∧
    (if p.again then frame after post else post = after)
  counter : alive post (num p.finalValue)
  supply : Allocation post.val (n + p.route.count)
  plan : Series.Plan cfg st cx p.code post.val (result "normal" (scalar p.prior.value))

theorem Program.run (p : Program) {addr v : T} {alive : St → T → Prop} {frame : St → St → Prop}
    (bridge : Projects (Execution.Derives cfg))
    (h : Numeric.Access cfg cx p.label strict addr alive frame)
    (env : ∀ {s t v}, Extension s t n p.route.count → alive s v → alive t v)
    (stock : ∀ {s t i}, frame s t → Allocation s.val i → Allocation t.val i)
    (alloc : Allocation st.val n) (old : alive st v) :
    ∃ post, Finished cfg st cx p post n alive frame := by
  let stmt : Stmt := ⟨p.body,(p.shape bridge).2⟩
  have value : ∀ x, Normal x (scalar p.prior.value) :=
    fun _ => .value (.primitive p.prior.literal.value)
  let held : Switch.Saved := ⟨_,(value _).typed (h.resolve old).place.state⟩
  have one : ∀ {s}, frame st s → alive s (num (.ofNat 0)) →
      Normal s.val held.val ∧
        Effect cfg s.val cx.val stmt.val s.val (result "normal" held.val) :=
    fun fr seen => ⟨value _,p.first bridge (h.read seen) (stock fr alloc)⟩
  have two : ∀ {s}, frame st s → alive s (num (.ofNat 1)) →
      ∃ t, Extension s t n p.route.count ∧ alive t (num (.ofNat 1)) ∧
        Effect cfg s.val cx.val stmt.val t.val (Numeric.transfer p.again) := by
    intro s fr seen
    obtain ⟨t,extra,step⟩ := p.second bridge (h.read seen) (stock fr alloc)
    exact ⟨t,extra,env extra seen,step⟩
  obtain ⟨middle,change,last,before,added,after,final,effect⟩ :=
    h.rounds (labs := plain) (slot := held) (stmt := stmt)
      (kept := fun s t => Extension s t n p.route.count)
      bridge Loop.plain_source rfl old p.again one two
  have supply : Allocation last.val (n + p.route.count) := by
    split at after
    · exact stock after added.allocation
    · rw [after]; exact added.allocation
  exact ⟨last,⟨middle,change,before,added,after⟩,final,supply,
    Series.Plan.first (st := st) (cx := cx) effect⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
