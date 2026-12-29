import Test262DateJSONRealm
import ObjectTag
import Test262DescriptorRules

/-!
Generic receivers for the Date.prototype.toJSON algorithm. Function
identities select closures, independently of source-level names.
Calls record the real this and argument list. Object.prototype.valueOf
passes through the receiver. Object.prototype.toString uses IsArray and
its own well-known symbol, distinct from the conversion hook.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONCall
open Objects Objects.Dates
open GeneratorMeta (V key)
open Values (Text)

inductive Action where
  | raise (message : Text)
  | yields (value : V)
  deriving Lean.ToExpr

structure Event where
  fn : ObjectId
  receiver : V
  args : List V
  deriving DecidableEq, Lean.ToExpr

structure State where
  closures : List (ObjectId × Action) := []
  events : List Event := []
  wrappers : List (ObjectId × V) := []
  invalid : Bool := false

abbrev H := Heap State
abbrev Out := Outcome State V

def message (s : Text) := ({prototype := some 20} : Object).put (key "message")
  (.fresh (.primitive (.text s)))

def errorProto := ({prototype := some 7} : Object).put (key "constructor")
  (.data (.object 21) true false true)
def errorCtor := DateHintRealm.fn.put (key "prototype") (.data (.object 20) true false false)
def world (tail : List Object) : World State :=
  DateJSONRealm.world {} (errorProto::errorCtor::tail)

def find (i : ObjectId) : List (ObjectId × A) → Option A
  | [] => none
  | (j,a)::tail => if i = j then some a else find i tail

theorem found (a : A) (rest : List (ObjectId × A)) (i : ObjectId) :
    find i ((i,a)::rest) = some a := by rw [find,ite_eq_left rfl]

def register (h : H) (i : ObjectId) (a : Action) : H :=
  {h with extra := {h.extra with closures := (i,a)::h.extra.closures}}

def push (h : H) (fn : ObjectId) (self : V) (args : List V) : H :=
  {h with extra := {h.extra with events := h.extra.events ++ [⟨fn,self,args⟩]}}

def perform (h : H) (fn : ObjectId) (self : V) (args : List V) (a : Action) : Out :=
  let t := push h fn self args
  match a with
  | .yields v => (.normal v,t)
  | .raise s => (.throwValue (.object t.nodes.length),(t.allocate (message s)).2)

theorem raised (h : H) (fn : ObjectId) (self : V) (args : List V) (s : Text) :
    ∃ i t, perform h fn self args (.raise s) = (.throwValue (.object i),t) ∧
      h.node i = none ∧ t.node i = some (message s) ∧
      t.extra.events = h.extra.events ++ [⟨fn,self,args⟩] ∧
      ∀ j o, h.node j = some o → t.node j = some o :=
  ⟨_,_,rfl,h.allocate_fresh (message s),(push h fn self args).node_allocate _,rfl,
    fun _ _ hit => Heap.allocate_preserves (h := push h fn self args) hit _⟩

def getter : Calls State := fun i self args h =>
  match find i h.extra.closures with
  | some a => perform h i self args a
  | none => (.typeError,{h with extra := {h.extra with invalid := true}})

def read (h : H) (i : ObjectId) (k : Key) (receiver : V) : Option Out := do
  let out ← get getter h i k receiver 4
  guard (!out.2.extra.invalid)
  return out

theorem read_get {h i k receiver out} (ok : read h i k receiver = some out) :
    Get getter h i k receiver 4 out := by
  unfold read at ok
  obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp ok
  exact get_iff.mpr (got.trans ((DescriptorScripts.guard_then.mp rest).2))

def box : Boxing.Realm State :=
  ⟨7,fun _ => none,fun s i v => {s with wrappers := (i,v)::s.wrappers}⟩

def tags : Tagging.Operations State where
  realm := box
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k v := if k = Tagging.tagKey then read h i (.symbol 1) v else none

theorem different_tags : Key.symbol 1 ≠ Key.symbol DateHintRealm.symbol := by decide

def callable (h : H) : V → Bool
  | .object i => DateJSONRealm.realm.calls i || (find i h.extra.closures).isSome
  | _ => false

def invoke (h : H) (fn self : V) (args : List V) : Option Out := do
  let .object i := fn | none
  if i = 15 then
    let .object _ := self | none
    return (.normal self,h)
  if i = 16 then Tagging.run tags h self else do
    let a ← find i h.extra.closures
    return perform h i self args a

theorem original (h : H) (i : ObjectId) :
    invoke h (.object 15) (.object i) [] = some (.normal (.object i),h) ∧
    Boxing.Executes box h .valueOf (.object i) ⟨.normal i,h,[]⟩ :=
  ⟨rfl,Boxing.run_iff.mp (Boxing.direct_object box h i).2.2⟩

theorem ordinary_tag {h self out} (ok : invoke h (.object 16) self [] = some out) :
    Tagging.Describes tags h self out := by
  exact Tagging.sound ok

def ops : ToJSON.Ops State :=
  ⟨box,⟨fun h i k => read h i k (.object i),callable,invoke⟩,DateHintRealm.symbol⟩

end JsProof.Test262.DateJSONCall
