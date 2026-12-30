import Test262GlobalLayerCells
import Test262FunctionNewRealm

/-!
One Script reserves all three lexical names before executing its statements. The nested variant reserves each declaration separately as the host evaluates three new Scripts against the same global environment. The empty class name is immutable internally and mutable externally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalLayer
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)

def a := key "test262let"
def b := key "test262const"
def c := key "test262class"

def ctor := GeneratorMeta.fn 1 "test262class" 0 [GeneratorMeta.link 3 false]
def initial (g : Object) : Heap Unit := ⟨[{},GeneratorMeta.fn 0 "" 0,g],()⟩
def create (g : Object) := ((initial g).allocate (FunctionNew.ordinaryPrototype 4)).2.allocate ctor

def classValue := Objects.Value.object 4
def ClassBorn (e : Env) :=
  let h := initial e.target
  let (id,t) := create e.target
  id = 4 ∧ h.node 3 = none ∧ h.node 4 = none ∧
  t.node 2 = some e.target ∧ t.node 3 = some (FunctionNew.ordinaryPrototype 4) ∧
  t.node 4 = some ctor ∧
  ctor.own (key "prototype") = some (Descriptor.data (.object 3) false false false) ∧
  (FunctionNew.ordinaryPrototype 4).own (key "constructor") =
    some (Descriptor.data classValue true false true) ∧
  (∃ name : Env, (pending e c false).initialize c classValue = some name ∧
    name.read (.script true) c = some classValue ∧
    ∀ v : V, write true name c v = some (Objects.Completion.typeError,name))

theorem created (e : Env) : ClassBorn e :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_,TopLevel.initialize_head ..,TopLevel.read_head ..,
    fun _ => blocked ..⟩

inductive Body where
  | eliminate
  | assign (first second third fourth fifth : Nat)
  deriving Repr, Lean.ToExpr

def Body.values : Body → V × V × V
  | .eliminate => (.undef,.primitive .null,classValue)
  | .assign _ y z _ v => (number y,number z,number v)

def Body.start : Body → V
  | .eliminate => .undef
  | .assign x .. => number x

def endOf (strict : Bool) (k : Key) (act : Body) (e : Env) (v : V) (result : Env) :=
  e.read (.script strict) k = some v ∧
  match act with
  | .eliminate => strict = false ∧ erase strict e k = some (false,result)
  | .assign _ _ _ _ _ => e.target.own k = none ∧ result = e

def entry (p : Body) (nested : Bool) : Env :=
  ⟨{extensible := !(nested && match p with | .assign .. => true | .eliminate => false)},[]⟩

def reserveAll (nested strict : Bool) (e : Env) := do
  let t ← reserve (if nested then false else strict) e a true
  if nested then return t
  reserve strict (← reserve strict t b false) c true

def call (nested : Bool) (k : Key) (w : Bool) (e : Env) :=
  if nested then reserve false e k w else some e

def beforeA (p : Body) (nested : Bool) :=
  let t := pending (entry p nested) a true
  if nested then t else pending (pending t b false) c true

def afterA (p : Body) (nested : Bool) :=
  let t := installed (beforeA p nested) a true p.start
  match p with
  | .eliminate => t
  | .assign _ y .. => installed t a true (number y)

def beforeB (p : Body) (nested : Bool) :=
  let t := afterA p nested
  if nested then pending t b false else t

def afterB (p : Body) (nested : Bool) :=
  installed (beforeB p nested) b false p.values.2.1

def beforeC (p : Body) (nested : Bool) :=
  let t := afterB p nested
  if nested then pending t c true else t

def finish (p : Body) (nested : Bool) :=
  let t := installed (beforeC p nested) c true classValue
  match p with
  | .eliminate => t
  | .assign _ _ _ _ v => installed t c true (number v)

def LetDone (strict nested : Bool) (p : Body) :=
  let e := beforeA p nested
  let t := installed e a true p.start
  let u := afterA p nested
  reserveAll nested strict (entry p nested) = some e ∧
  e.initialize a p.start = some t ∧
  (match p with
   | .eliminate => t = u
   | .assign _ v .. => write strict t a (number v) = some (.normal (),u)) ∧
  endOf strict a p u p.values.1 u

def ConstDone (strict nested : Bool) (p : Body) :=
  let e := beforeB p nested
  let u := afterB p nested
  call nested b false (afterA p nested) = some e ∧
  e.initialize b p.values.2.1 = some u ∧
  (match p with
   | .eliminate => True
   | .assign _ _ _ v _ => write strict u b (number v) = some (Objects.Completion.typeError,u)) ∧
  endOf strict b p u p.values.2.1 u

def ClassDone (strict nested : Bool) (p : Body) :=
  let e := beforeC p nested
  let t := installed e c true classValue
  let u := finish p nested
  call nested c true (afterB p nested) = some e ∧
  ClassBorn e ∧ e.initialize c classValue = some t ∧
  (match p with
   | .eliminate => t = u
   | .assign _ _ _ _ v => write strict t c (number v) = some (.normal (),u)) ∧
  endOf strict c p u p.values.2.2 u

def Complete (strict nested : Bool) (p : Body) :=
  let u := finish p nested
  LetDone strict nested p ∧ ConstDone strict nested p ∧ ClassDone strict nested p ∧
  u.target = (entry p nested).target ∧
  u.read (.script strict) a = some p.values.1 ∧
  u.read (.script strict) b = some p.values.2.1 ∧
  u.read (.script strict) c = some p.values.2.2

theorem elimination (nested : Bool) : Complete false nested .eliminate := by
  cases nested <;>
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,trivial,rfl,rfl,rfl⟩,
      ⟨rfl,created _,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem assignments (strict nested : Bool) (x y z w v : Nat) :
    Complete strict nested (.assign x y z w v) := by
  cases nested <;>
    exact ⟨⟨rfl,rfl,replace ..,rfl,rfl,rfl⟩,⟨rfl,rfl,blocked ..,rfl,rfl,rfl⟩,
      ⟨rfl,created _,rfl,replace ..,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.GlobalLayer
