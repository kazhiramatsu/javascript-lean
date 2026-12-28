import Test262TemplateFlowRun
import ObjectLineage

/-!
The tag returns the constructor, which is then called by new. Ordinary [[Construct]] reads its own prototype, creates the receiver, binds the formal, stores it in arg and returns the receiver on normal fallthrough.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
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
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open TemplateTags (assign_read)

namespace New

def ctor := FunctionNew.ordinary ArrowBindings.initial "Constructor" 1
def tag := FunctionNew.ordinary ctor.2 "tag" 1
def initial : State := ⟨tag.2,[]⟩
def declared := VariableHoist.allocate false
  (["Constructor","tag","arg","instance","templateObject"].map key)

def setup : Option Object := do
  let g ← assign declared "Constructor" (.object ctor.1)
  let g ← assign g "tag" (.object tag.1)
  assign g "arg" (.primitive .null)

theorem installed :
    initial.heap.node ctor.1 = some (FunctionNew.ordinaryFunction "Constructor" 1 5) ∧
    initial.heap.node tag.1 = some (FunctionNew.ordinaryFunction "tag" 1 7) ∧
    tag.1 ≠ ctor.1 := ⟨rfl,rfl,by decide⟩

def want (v : Option Text) : V := match v with
  | none => .undef
  | some s => .primitive (.text s)

def deny : Calls Object := fun _ _ _ h => (.typeError,h)

def combine (h : Store) (g : Object) : Heap Object := ⟨h.nodes,g⟩

def lookup (h : Heap Object) : Option V := do
  let (.normal proto,_) ← get deny h ctor.1 (key "prototype") (.object ctor.1) h.nodes.length
    | none
  pure proto

theorem resolved {h : Heap Object} (read : lookup h = some v) :
    Get deny h ctor.1 (key "prototype") (.object ctor.1) h.nodes.length (.normal v,h) := by
  obtain ⟨⟨c,t⟩,step,ok⟩ := unpack read
  cases c with
  | normal x =>
    cases Option.some.inj ok
    have proof := get_iff.mpr step
    have kept : t = h := by
      obtain ⟨_,_,hit⟩ := proof
      generalize _root_.Option.map _ _ = d at hit
      cases hit <;> rfl
    exact kept ▸ proof
  | _ => cases ok

def body (v : V) : FunctionNew.Base.Body Object := fun _ h => do
  let g ← assign h.extra "arg" v
  pure (.normal .undef,{h with extra := g})

def allocate (h : Store) (v : V) :=
  h.allocate (FunctionNew.Base.fresh 0 v)

structure Allocation where
  id : ObjectId
  after : Store
  globals : Object

def make (h : Store) (g : Object) (arg : V) : Option Allocation := do
  let proto ← lookup (combine h g)
  let (id,u) := allocate h proto
  let vars ← assign g "arg" arg
  pure ⟨id,u,vars⟩

structure Created (h : Store) (g : Object) (arg : V) (r : Allocation) : Prop where
  allocated : ∃ proto, lookup (combine h g) = some proto ∧ allocate h proto = (r.id,r.after)
  assigned : assign g "arg" arg = some r.globals

theorem make_iff : make h g x = some r ↔ Created h g x r := by
  constructor
  · intro ok
    obtain ⟨proto,read,ok⟩ := unpack ok
    obtain ⟨v,set,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨proto,read,rfl⟩,set⟩
  · rintro ⟨⟨proto,read,made⟩,set⟩
    refine repack read ?_
    change (do
      let (id,t) := allocate h proto
      let vars ← assign g "arg" x
      pure (Allocation.mk id t vars)) = some r
    rw [made]
    exact repack set rfl

theorem Created.constructed (ok : Created h g x r) :
    FunctionNew.Base.Constructed deny (body x) 0 ctor.1 h.nodes.length
      (combine h g) (.normal (.object r.id),combine r.after r.globals) ∧
    h.node r.id = none ∧ global r.globals "arg" = some x := by
  obtain ⟨⟨proto,read,alloc⟩,set⟩ := ok
  have lifted : (combine h g).allocate (FunctionNew.Base.fresh 0 proto) =
      (r.id,combine r.after g) := by
    have step := congrArg (fun (p : ObjectId × Store) => (p.1,combine p.2 g)) alloc
    exact step
  exact ⟨FunctionNew.Base.returned_primitive (x := .undef) (resolved read) lifted
    (repack set rfl),(FunctionNew.Base.entered_at alloc).1,assign_read set⟩

theorem Created.advance (ok : Created w.heap g x r) : Advance w ⟨r.after,w.cache⟩ := by
  obtain ⟨_,_,step⟩ := ok.allocated
  exact TemplateCache.grows (FunctionNew.Base.entered_at step).2.2

end New

end JsProof.Test262.TemplateFlow
