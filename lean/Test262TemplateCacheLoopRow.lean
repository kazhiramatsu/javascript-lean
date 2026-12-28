import Test262TemplateCacheLoopIteration

/-!
Both the ordinary loop and the nested eval loop perform two successful
visits to one site. The first argument is pushed onto the same captured
array. Intermediate array writes advance the template registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheLoop
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)

def tag := FunctionNew.ordinary ArrowBindings.initial "tag" 1
def emptyArray := tag.2.allocate (Arrays.build (some base) 0 [])
def target := emptyArray.1
def initial : State := ⟨emptyArray.2,[]⟩

theorem ready : Coherent initial ∧
    initial.heap.node target = some (Arrays.build (some base) 0 []) :=
  ⟨TemplateCache.empty _,Heap.node_allocate tag.2 _⟩

def env (outer : Option Nat) (inner : Nat) : Env
  | "a" => some (num (outer.getD 1))
  | "b" => outer.map (fun _ => num inner)
  | _ => none

def site : Option Nat → Site
  | none => ⟨0,0,0⟩
  | some i => ⟨0,i+1,0⟩

structure Event where
  tagArgs : TemplateCache.Invoke.Result
  heap : Store

def Event.after (e : Event) : State := ⟨e.heap,e.tagArgs.world.cache⟩

def visit (l : Code) (outer : Option Nat) (inner : Nat) (w : State) : Option Event := do
  let r ← invoke w (site outer) base l (env outer inner)
  let t ← Append.push r.world.heap target [.object r.pointer]
  pure ⟨r,t⟩

structure Visited (l : Code) (outer : Option Nat) (inner : Nat) (w : State) (e : Event) : Prop where
  call : Called w (site outer) base l (env outer inner) e.tagArgs
  push : Append.push e.tagArgs.world.heap target [.object e.tagArgs.pointer] = some e.heap

theorem visit_iff (good : Coherent w) :
    visit l outer inner w = some e ↔ Visited l outer inner w e := by
  constructor
  · intro ok
    obtain ⟨_,ran,ok⟩ := unpack ok
    obtain ⟨_,put,ok⟩ := unpack ok
    cases ok
    exact ⟨(invoke_iff good).mp ran,put⟩
  · intro ok
    exact repack ((invoke_iff good).mpr ok.call) (repack ok.push rfl)

theorem Visited.advance (v : Visited l outer inner w e) : Advance w e.after :=
  (TemplateCache.advance v.call.issued).trans (push_advance v.push)

abbrev Row := Event × Event
def row (l : Code) (outer : Option Nat) := twice (visit l outer) Event.after
def done (r : Row) := r.2.after
def Executed (l : Code) (outer : Option Nat) (w : State) (r : Row) :=
  Iterates (Visited l outer) Event.after 0 w [r.1,r.2] (done r)

theorem row_iff (good : Coherent w) : row l outer w = some r ↔ Executed l outer w r := by
  obtain ⟨first,second⟩ := r
  rw [row,twice_iff,Executed,done,two_runs]
  constructor
  · rintro ⟨a,b⟩
    have first := (visit_iff good).mp a
    exact ⟨first,(visit_iff (first.advance.coherent good)).mp b⟩
  · rintro ⟨a,b⟩
    exact ⟨(visit_iff good).mpr a,(visit_iff (a.advance.coherent good)).mpr b⟩

theorem Executed.moves (r : Executed l outer w pair) :
    Advance w (done pair) :=
  ((two_runs.mp r).1.advance).trans (two_runs.mp r).2.advance

theorem Executed.equal (r : Executed l outer w pair) (good : Coherent w) :
    pair.1.tagArgs.pointer = pair.2.tagArgs.pointer ∧
    Live (done pair).heap base pair.1.tagArgs.pointer l.parts := by
  obtain ⟨a,b⟩ := two_runs.mp r
  have same := identity good a.call.issued (push_advance a.push) b.call.issued
  have c := (TemplateCache.advance b.call.issued).coherent (a.advance.coherent good)
  have live := TemplateCache.preserves_live (push_advance b.push) c b.call.issued.recorded
  have eq := same.1.mpr rfl
  refine ⟨eq,?_⟩
  rw [eq]
  exact live

end JsProof.Test262.TemplateCacheLoop
