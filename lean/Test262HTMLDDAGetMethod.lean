import ObjectHTMLDDA
import ObjectDefineProperty
import Test262GeneratorMetaSyntax

/-! A small host projection for GetMethod. A branded value is an
object, can carry own accessors and can be called. Recording the
receiver and actual arguments distinguishes a method call from a
bare callback and an empty argument list from one undefined argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAGetMethod
open Objects
open GeneratorMeta (V key flag guarded)

inductive Event where
  | lookup (i : ObjectId) (k : Key)
  | getter (i : V)
  | call (receiver : V) (args : List V)
  | unsupported
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Trace := List Event
abbrev World := Heap Trace
def slot : ObjectId := 0
def hostId : ObjectId := 1
def root : ObjectId := 2
def descId : ObjectId := 3
def getterId : ObjectId := 4
def tag : V := .object slot

def initial : World := ⟨[
  {prototype := some root},
  {extensible := false,properties := [(key "IsHTMLDDA",.data tag false true false)]},
  {}],[]⟩

def logEvent (h : World) (e : Event) := {h with extra := h.extra ++ [e]}

def getter : Calls Trace := fun fn self args h =>
  if fn = getterId ∧ args = [] then (.normal tag,logEvent h (.getter self))
  else (.typeError,logEvent h .unsupported)

def lookup (h : World) (i : ObjectId) (k : Key) :=
  Objects.get getter (logEvent h (.lookup i k)) i k (.object i) h.nodes.length

def callable (_ : World) (fn : V) := decide (fn = tag)

def invoke (h : World) (fn this : V) (args : List V) : Option (Outcome Trace V) := do
  guard (callable h fn)
  HTMLDDA.call (logEvent h (.call this args)) args

def Supported : List V → Prop
  | [] | .primitive .undef :: _ | .primitive (.text []) :: _ => True
  | _ => False

theorem invoked {h fn self args v t} (ok : invoke h fn self args = some (.normal v,t)) :
    fn = tag ∧ Supported args ∧ v = .primitive .null ∧ t = logEvent h (.call self args) := by
  unfold invoke at ok
  obtain ⟨_,test,ran⟩ := Assign.bind_some_iff.mp ok
  refine ⟨of_decide_eq_true (guarded test),?_⟩
  cases args with
  | nil => cases ran; exact ⟨trivial,rfl,rfl⟩
  | cons a more =>
    cases a with
    | primitive p =>
      cases p with
      | undef => cases ran; exact ⟨trivial,rfl,rfl⟩
      | text s =>
        cases s with
        | nil => cases ran; exact ⟨trivial,rfl,rfl⟩
        | cons => cases ran
      | _ => cases ran
    | _ => cases ran

theorem published : Get getter initial hostId (key "IsHTMLDDA") (.object hostId) 1
    (.normal tag,initial) := get_iff.mpr rfl

theorem callable_object : callable initial tag = true ∧ HTMLDDA.nullish tag = false ∧
    HTMLDDA.truth slot tag = false := ⟨rfl,rfl,rfl⟩

theorem looked_up {h i k v t} (ok : lookup h i k = some (.normal v,t)) :
    Get getter (logEvent h (.lookup i k)) i k (.object i) h.nodes.length (.normal v,t) :=
  get_iff.mpr ok

def hooks : Objects.Properties.Hooks Trace :=
  ⟨getter,fun _ i => decide (i = getterId ∨ i = slot)⟩

def attributes : Object := {prototype := some root,properties :=
  [(key "get",.fresh (.object getterId)),(key "configurable",.fresh (flag true))]}

def ready : World :=
  let (d,h) := initial.allocate {prototype := some root}
  let (_,t) := h.allocate {}
  t.setNode d attributes

theorem fresh :
    (initial.allocate {prototype := some root}).1 = descId ∧
    ((initial.allocate {prototype := some root}).2.allocate {}).1 = getterId ∧
    ready.node descId = some attributes ∧ ready.node getterId = some {} :=
  ⟨rfl,rfl,rfl,rfl⟩

def accessor := Descriptor.accessor (some getterId) none false true

def install (k : Key) : Option World := do
  let (.normal v,t) ← Objects.Properties.defineProperty .object hooks ready 3 tag k
    (.object descId) | none
  guard (decide (v = tag))
  let obj ← t.node slot
  guard (decide (obj.own k = some accessor))
  return t

def Installed (k : Key) (h : World) : Prop :=
  ∃ d t before after,
    Objects.Properties.toDescriptor hooks ready 3 (.object descId) = some (.normal d,t) ∧
    d.valid = true ∧ t.node slot = some before ∧ Objects.Properties.Applied before k d after ∧
    h.node slot = some after ∧ h = t.setNode slot after ∧ after.own k = some accessor ∧
    ∀ j, j ≠ k → after.own j = before.own j

theorem installed {k h} (ok : install k = some h) : Installed k h := by
  unfold install at ok
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,right,rest⟩ := Assign.bind_some_iff.mp rest
    have same := of_decide_eq_true (guarded right)
    rw [same] at ran
    obtain ⟨obj,got,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    obtain ⟨d,t,b,a,convert,valid,node,put,found,state⟩ :=
      Objects.Properties.successful_definition (hooks:=hooks) (h:=ready)
        (fuel:=3) (v:=.object descId) (i:=slot) (k:=k) ran
    cases Option.some.inj (found.symm.trans got)
    exact ⟨_,_,_,_,convert,valid,node,put,found,state,of_decide_eq_true (guarded hit),put.frame.2.2⟩
  · cases rest

end JsProof.Test262.HTMLDDAGetMethod
