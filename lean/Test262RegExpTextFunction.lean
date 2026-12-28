import Test262RegExpTextCode
import Test262RegExpStatementShape
import Test262RegExpTextScan
import Test262GlobalNames

/-! A function closing over one Script const. Allocate its function
and ordinary prototype during declaration instantiation. The const is a
separate uninitialized lexical binding until the string initializer
runs. Local formals have distinct names guaranteed by the reader. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrowedText
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open GeneratorMeta (fn link)
open RegExpStatement (base later second_id)
open TopLevel (Env)

structure Header where
  name : String
  textName : String
  subject : Text
  formal : String
  extra : Option String
  deriving Lean.ToExpr

def Header.arity (f : Header) := if f.extra.isSome then 2 else 1
def Header.input (f : Header) := Objects.Value.primitive (.text f.subject)
def Header.names (f : Header) := [f.name,f.textName,f.formal] ++ f.extra.toList

def Header.functionNode (f : Header) (p : ObjectId) :=
  fn functionPrototype f.name f.arity [link p true]

def define (h : World) (f : Header) : World :=
  let (i,t) := h.allocate (f.functionNode (h.nodes.length+1))
  (t.allocate (base i)).2

theorem shape (h : World) (f : Header) :
    let i := h.nodes.length
    let p := i+1
    let t := define h f
    h.node i = none ∧ h.node p = none ∧
    t.node i = some (f.functionNode p) ∧ t.node p = some (base i) := by
  let node := f.functionNode (h.nodes.length+1)
  let home := base h.nodes.length
  have idx := second_id h node home
  have miss := later h node home
  have here := (h.allocate node).2.node_allocate home
  rw [idx] at miss here
  exact ⟨h.allocate_fresh node,miss,Heap.allocate_preserves (h.node_allocate node) _,here⟩

def initializeEnv (o : Object) (f : Header) :=
  ∀ strict, ∃ a b, (Env.mk o []).declare (.script strict) (key f.textName) .constant = some a ∧
    a.read (.script strict) (key f.textName) = none ∧
    a.initialize (key f.textName) f.input = some b ∧
    b.read (.script strict) (key f.textName) = some f.input ∧ b.target = o

theorem initialized (o : Object) (f : Header) : initializeEnv o f := by
  intro strict
  exact ⟨_,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,
    TopLevel.read_head _ _ _ _,rfl⟩

def install (h : World) (f : Header) : Option World :=
  if Strings.allowed f.subject then
    GlobalVar.bindFunction globalId (define h f) (key f.name) h.nodes.length
  else none

structure Installed (h : World) (f : Header) (t : World) : Prop where
  ready : Text.Representable f.subject
  fresh : h.node h.nodes.length = none
  shape : (define h f).node h.nodes.length = some (f.functionNode (h.nodes.length+1))
  parent : (define h f).node (h.nodes.length+1) = some (base h.nodes.length)
  global : GlobalVar.FunctionBound globalId getter (define h f) (key f.name) h.nodes.length t
  lexical : initializeEnv ((t.node globalId).getD {}) f

theorem installed (ok : install h f = some t) : Installed h f t := by
  unfold install at ok
  split at ok
  next yes =>
    obtain ⟨first,_,here,home⟩ := shape h f
    exact ⟨Strings.allowed_iff.mp yes,first,here,home,GlobalVar.functionBound getter ok,
      initialized _ _⟩
  next => cases ok

def Local (name : String) (v : Objects.Value) :=
  ∀ strict, ∃ a b, (Env.mk {} []).declare (.script strict) (key name) .mutable = some a ∧
    a.initialize (key name) v = some b ∧ b.read (.script strict) (key name) = some v

theorem local_binding (name : String) (v : Objects.Value) : Local name v := by
  intro strict
  exact ⟨_,_,rfl,TopLevel.initialize_head _ _ _ _,TopLevel.read_head _ _ _ _⟩

end JsProof.Test262.RegExpBorrowedText
