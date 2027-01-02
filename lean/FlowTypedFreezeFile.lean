import FlowTypedFreezeRefuse

/-! Check each freeze attempt and subsequent operation on exactly the
state preserved by the TypeError. The two byte orders and all element
types are retained, independently of any numerical test coverage. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFreezeComposition
open TypedFreeze TypedViewPlan TypedViewComposition
open IteratorResize (Region Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Witness Element)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {p : TypedFreeze.Program} {xs : List TypedFreeze.Op}

def run (l : Layout) (e : Element) : TypedFreeze.Op → Code State Unit
  | .change n => move e n
  | .freeze x expected => refuse l e x expected

theorem steps_iff : Done e le (run l e) (s,b) xs ↔ Steps l e le s b xs := by
  induction xs generalizing s b with
  | nil =>
    rw [stop]
    exact ⟨Steps.nil,fun ok => by cases ok; assumption⟩
  | cons op xs ih =>
    rw [more]
    cases op with
    | change n =>
      constructor
      · rintro ⟨image,t,c,act,rest⟩
        obtain ⟨width,d,moved,eq⟩ := move_iff.mp act
        cases eq
        exact .move image width moved (ih.mp rest)
      · intro prev
        cases prev with
        | move image width moved rest =>
          exact ⟨image,_,_,move_iff.mpr ⟨width,_,moved,rfl⟩,ih.mpr rest⟩
    | freeze x expected =>
      constructor
      · rintro ⟨_,t,c,act,rest⟩
        obtain ⟨rfl,eq,r,found,size,done⟩ := refuse_iff.mp act
        cases eq
        exact .refuse found size done (ih.mp rest)
      · intro prev
        cases prev with
        | refuse found size done rest =>
          have tail := ih.mpr rest
          obtain ⟨_,path⟩ := tail
          exact ⟨start_image path,_,_,refuse_iff.mpr ⟨rfl,rfl,_,found,size,done⟩,_,path⟩

def Checked (p : TypedFreeze.Program) :=
  ∀ c ∈ p, ∀ (e : Element) (le : Bool), Ready c.layout e le ∧
    Done e le (run c.layout e) (zero,first e) c.actions

theorem checked_iff : Checked p ↔ Verified p :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    and_congr ready_iff steps_iff

def execute (e : Element) (le : Bool) (c : TypedFreeze.Case) :=
  (beginViews c.layout e le).bind fun _ =>
    (Flow.Linear.isolate (zero,first e)
      (block e le (run c.layout e) c.actions)).bind fun _ => .done ()

/-- Repeated tests each open a fresh backing block. -/
theorem program_trace (ok : Checked p) (e : Element) (le : Bool) :
    Trace (Flow.Series.compile (execute e le) p) () () () := by
  apply TypedArrayVisits.each.mpr
  intro a mem
  obtain ⟨⟨_,_,_,_,init,_⟩,u,ran⟩ := ok a mem e le
  rw [execute,TypedArrayFactoryComposition.followed]
  exact ⟨init,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨((),u),(),Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedFreeze.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem pass {src header body : String} {ts : Lex.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedFreeze.pass joined comment lex parsed accepted strict)

end JsProof.Test262.TypedFreezeComposition
