import FlowTemporalChainInput
import FlowTemporalDistanceProjection

/-!
Replay global declaration and write effects. The source grammar
binds calendar and cases lexically and writes the loop name, current
result and intermediate variables on the Script global object. A
per-iteration inCal binding is immutable and local to that iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalChainComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalChain (Assertion)
variable {ctx : TemporalChain.Program} {x : Assertion} {xs ys : List Assertion}
  {name : String} {ref src h : ObjectId} {extra : Option ObjectId} {other : Option Fields}
  {original : DateValue}

open Flow.Counter (edit edit_iff)
open TemporalMoveComposition (declarations)
open TemporalChain (scope names Vars)
variable {ks : List Key} {k : Key} {value : V}

def Lexical (strict : Bool) (p : Params) (i : ObjectId) (e : Env) :=
  ∃ u v m f : Env,
    Flow.Counter.Trace (edit fun s => s.declare (.script strict) (key "calendar") .constant)
      ⟨{},[]⟩ () u ∧
    Flow.Counter.Trace (edit fun s => s.declare (.script strict) (key "cases") .constant) u () v ∧
    Flow.Counter.Trace (edit fun s => s.initialize (key "calendar") (str p.system.name)) v () m ∧
    Flow.Counter.Trace (edit fun s => s.initialize (key "cases") (.object i)) m () f ∧
    ∀ k, f.read (.script strict) k = e.read (.script strict) k

theorem lexical_iff :
    Lexical strict p i e ↔ TemporalChain.Initialize strict p i e := by
  constructor
  · rintro ⟨u,v,m,f,one,two,init,bind,eq⟩
    rw [edit_iff] at one two init bind
    exact ⟨u,v,m,one,two,init,f,bind,eq⟩
  · rintro ⟨u,v,m,one,two,init,f,bind,eq⟩
    refine ⟨u,v,m,f,?_,?_,?_,?_,eq⟩
    all_goals rw [edit_iff]; assumption

theorem declare_iff :
    TemporalPlans.Trace (declarations strict .variable ks) e () f ↔
      TemporalChain.Declare strict e ks f := by
  induction ks generalizing e with
  | nil =>
    rw [TemporalPlans.trace_iff,declarations,Flow.Series.empty]
    exact ⟨fun h => by cases h; exact .done,fun ok => by cases ok; rfl⟩
  | cons k ks ih =>
    rw [TemporalMoveComposition.head_iff]
    constructor
    · rintro ⟨_,first,rest⟩; exact .more first (ih.mp rest)
    · intro ok; cases ok with | more first rest => exact ⟨_,first,ih.mpr rest⟩

def Write (strict : Bool) (e : Env) (k : Key) (value : V) (f : Env) :=
  Flow.Counter.Trace (edit fun s => s.assign (.script strict) k value) e () f ∧
  Flow.Counter.Trace (Flow.Counter.see strict k value) f () f ∧
  f.locals = e.locals ∧ ∀ q, q ≠ k → f.target.own q = e.target.own q

theorem write_iff :
    Write strict e k value f ↔ TemporalChain.Write strict e k value f := by
  rw [Write,edit_iff,Flow.Counter.see_iff,and_iff_left rfl]
  exact ⟨fun ⟨assign,read,locals,other⟩ => ⟨assign,read,locals,other⟩,
    fun h => ⟨h.assign,h.read,h.locals,h.other⟩⟩

def InCal (strict : Bool) (e : Env) (i : ObjectId) :=
  ∃ f g : Env, Flow.Counter.Trace
    (edit fun s => s.declare (.script strict) (key "inCal") .constant) e () f ∧
    Flow.Counter.Trace (edit fun s => s.initialize (key "inCal") (.object i)) f () g ∧
    Flow.Counter.Trace (Flow.Counter.see strict (key "inCal") (.object i)) g () g ∧
    ∀ x, g.assign (.script strict) (key "inCal") x = none

theorem inCal_iff : InCal strict e i ↔ TemporalChain.Bind strict e i := by
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [edit_iff,edit_iff,Flow.Counter.see_iff,and_iff_left rfl]

def AssignPair (strict : Bool) (e : Env) (name : String) (ref : ObjectId) (f : Env) :=
  ∃ g, Write strict e (key "name") (str name) g ∧
    Write strict g (key "result") (.object ref) f ∧
    Flow.Counter.Trace (Flow.Counter.see strict (key "name") (str name)) f () f

theorem assign_iff :
    AssignPair strict e name ref f ↔ TemporalChain.Entry strict e name ref f := by
  refine exists_congr fun _ => ?_
  rw [write_iff,write_iff,Flow.Counter.see_iff,and_iff_left rfl]

def assignPair (strict : Bool) (e : Env) (name : String) (ref : ObjectId) : Option Env := do
  let g ← e.assign (.script strict) (key "name") (str name)
  g.assign (.script strict) (key "result") (.object ref)

theorem assign_image (ok : AssignPair strict e name ref f) :
    assignPair strict e name ref = some f := by
  obtain ⟨_,first,last,_⟩ := assign_iff.mp ok
  exact Assign.bind_some_iff.mpr ⟨_,first.assign,last.assign⟩

end JsProof.Test262.TemporalChainComposition
