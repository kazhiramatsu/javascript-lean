import ObjectRegExpRecompileData
import Test262RegExpCompileAlias
import Test262RegExpAccessorDefine

/-! Two declared regexps, a list of numeric observer bindings and
an ordinary descriptor object share one Script heap. Var declarations
are installed before any initializer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
open Objects
open PrimitiveHome (key)
open RegExpRecompile (Machine number)
open RegExpSetSite (Literal)
open RegExpIterator (globalId functionPrototype)
open RegExpCompileAlias (declare Declared declared assign Assigned assigned)
open StringScripts (getter proto)

structure Entry where
  field : String
  counter : String
  deriving Lean.ToExpr

structure Setup where
  left : String
  first : Literal
  right : String
  second : Literal
  counters : List String
  name : String
  entries : List Entry
  deriving Lean.ToExpr

def Setup.names (x : Setup) := x.left :: x.right :: (x.counters ++ [x.name])

def defineId := RegExpRecompile.initial.heap.nodes.length
def initial : Machine :=
  let h := RegExpRecompile.initial.heap
  let o := (h.node RegExpSource.objectCtor).getD {}
  let u := (h.allocate (proto functionPrototype)).2
  ⟨u.setNode RegExpSource.objectCtor
    (o.put (key "defineProperties") (BoxedBrand.link defineId)),fun _ => none⟩

def definitions : List RegExpMatch.Lookup :=
  [⟨globalId,key "Object",.object RegExpSource.objectCtor⟩,
    ⟨RegExpSource.objectCtor,key "defineProperties",.object defineId⟩]

theorem pristine : RegExpMatch.Resolved initial.heap definitions := RegExpMatch.resolved rfl

def counters : Machine → List String → Option Machine
  | m,[] => some m
  | m,k :: xs => do
    let t ← GlobalVar.place globalId m.heap (key k) (.primitive (number 0))
    counters {m with heap := t} xs

inductive Counters : Machine → List String → Machine → Prop where
  | done : Counters m [] m
  | next : (∀ strict, GlobalVar.Placed globalId getter strict m.heap (key k)
      (.primitive (number 0)) h) → Counters {m with heap := h} xs t →
      Counters m (k :: xs) t

theorem zeros (ok : counters m ks = some t) : Counters m ks t := by
  induction ks generalizing m with
  | nil => cases ok;exact .done
  | cons k ks ih =>
    rw [counters] at ok
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (GlobalVar.placed getter hit) (ih rest)

def start (s : Setup) : Option Machine := do
  let a ← declare initial s.names
  let b ← assign a s.left (.literal s.first)
  let c ← assign b s.right (.literal s.second)
  counters c s.counters

def Started (s : Setup) (t : Machine) :=
  ∃ a b c, Declared initial s.names a ∧ Assigned a s.left (.literal s.first) b ∧
    Assigned b s.right (.literal s.second) c ∧ Counters c s.counters t

theorem started (ok : start s = some t) : Started s t := by
  obtain ⟨a,d,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,e,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,f,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨a,b,c,declared d,assigned e,assigned f,zeros done⟩

end JsProof.Test262.RegExpCompileProperties
