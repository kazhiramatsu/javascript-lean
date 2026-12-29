import Test262ObjectAttributesLoop
import Test262Reflexivity

/-!
All three creation forms retain their own object and values, share Object.prototype and traverse bar, some, foo in that order. Global declaration instantiation happens once for the entire script. The existing property variable is reassigned on subsequent loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectAttributes
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open ReferenceDelete (context start put read own ordinary constant)
open ReferenceFields (World get write hooks CheckedGet CheckedSet)
open AnnexProperty (allowed permit)
open AccessorCatalogue (Family realm numeric)

open Objects.ForIn (Walk)

structure Data where
  bar : Bool
  n : Nat
  foo : Text
  deriving Lean.ToExpr

def Data.partialObject (d : Data) : Object := ordinary.put (key "bar") (.fresh (flag d.bar))

def Data.object (d : Data) : Object :=
  (d.partialObject.put (key "some") (.fresh (num d.n))).put (key "foo")
    (.fresh (.primitive (.text d.foo)))

theorem layout (d : Data) :
    d.object.prototype = some 1 ∧
    d.object.creationOrder = [key "bar",key "some",key "foo"] ∧
    d.object.own (key "bar") = some (.fresh (flag d.bar)) ∧
    d.object.own (key "some") = some (.fresh (num d.n)) ∧
    d.object.own (key "foo") = some (.fresh (.primitive (.text d.foo))) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

inductive Form where
  | literal | extend | construct
  deriving Lean.ToExpr

def Form.binding : Form → String
  | .literal => "obj"
  | .extend => "obj_"
  | .construct => "obj__"

def literal (o : Object) : Objects.Assignment.Env.Right Unit := fun h _ =>
  let (i,t) := h.allocate o
  some (.normal (.object i),t)

def freshObject (strict : Bool) : Objects.Assignment.Env.Right Unit := fun h _ => do
  let (.object i,t) ← read "Object" strict h | none
  let (.object proto,u) ← get t i (key "prototype") | none
  let (j,w) := u.allocate {prototype := some proto}
  pure (.normal (.object j),w)

def field (strict : Bool) (x k : String) (v : V) (h : World) : Option World := do
  let (.object i,t) ← read x strict h | none
  write t i (key k) v

theorem field_iff {strict x k v h t} : field strict x k v h = some t ↔
    ∃ i u, read x strict h = some (.object i,u) ∧ CheckedSet u i (key k) v t := by
  constructor
  · intro ok
    obtain ⟨⟨base,_⟩,got,ok⟩ := unpack ok
    cases base with
    | object => exact ⟨_,_,got,ReferenceFields.write_iff.mp ok⟩
    | _ => cases ok
  · rintro ⟨i,u,got,wrote⟩
    exact repack got (ReferenceFields.write_iff.mpr wrote)

def complete (strict : Bool) (x : String) (d : Data) (h : World) : Option World := do
  let h ← field strict x "some" (num d.n) h
  field strict x "foo" (.primitive (.text d.foo)) h

def create (strict : Bool) (f : Form) (d : Data) (h : World) : Option World := do
  match f with
  | .literal => put f.binding (literal d.object) h strict
  | .extend =>
    let h ← put f.binding (literal d.partialObject) h strict
    complete strict f.binding d h
  | .construct =>
    let h ← put f.binding (freshObject strict) h strict
    let h ← field strict f.binding "bar" (flag d.bar) h
    complete strict f.binding d h

structure Observation where
  keys : List Text
  count : Number
  after : World

def measure (strict : Bool) (f : Form) (d : Data) (h : World) : Option Observation := do
  let h ← create strict f d h
  let h ← put "count" (constant (num 0)) h strict
  let (.object i,h) ← read f.binding strict h | none
  let (keys,h) ← iterate strict "property" h i
  let (.primitive (.number n),h) ← read "count" strict h | none
  pure ⟨keys,n,h⟩

def Measured (strict : Bool) (f : Form) (d : Data) (h : World) (o : Observation) :=
  ∃ a b i c t,
    create strict f d h = some a ∧ put "count" (constant (num 0)) a strict = some b ∧
    read f.binding strict b = some (.object i,c) ∧
    Walk (update strict "property") c (Objects.ForIn.start i) o.keys t ∧ o.keys.Nodup ∧
    read "count" strict t = some (numeric o.count,o.after)

theorem measure_sound {strict f d h o} (ok : measure strict f d h = some o) :
    Measured strict f d h o := by
  obtain ⟨a,first,ok⟩ := unpack ok
  obtain ⟨b,zero,ok⟩ := unpack ok
  obtain ⟨⟨base,c⟩,ref,ok⟩ := unpack ok
  cases base with
  | object i =>
    obtain ⟨⟨keys,t⟩,steps,ok⟩ := unpack ok
    obtain ⟨⟨value,_⟩,last,ok⟩ := unpack ok
    cases value with
    | primitive prim =>
      cases prim <;> cases ok
      exact ⟨a,b,i,c,t,first,zero,ref,(actual steps).1,(actual steps).2,last⟩
    | _ => cases ok
  | _ => cases ok

def names := ["obj","count","property","obj_","obj__"]
def initial := start names

def bind (g : Object) (x : String) (v : V) := g.put (key x) (ReferenceDelete.cell v)

def current := bind (bind (VariableHoist.populate false ReferenceDelete.global (names.map key))
  "count" (num 3)) "property" (str "foo")

def assigned := bind current "obj" (.object 4)
def extended := bind assigned "obj_" (.object 5)
def constructed := bind extended "obj__" (.object 6)

def afterFirst (a : Data) := ((initial.setNode 0 assigned).allocate a.object).2
def afterSecond (a b : Data) := (((afterFirst a).setNode 0 extended).allocate b.object).2
def afterThird (a b c : Data) := (((afterSecond a b).setNode 0 constructed).allocate c.object).2

def result (h : World) : Observation :=
  ⟨[ascii "bar",ascii "some",ascii "foo"],.ofNat 3,h⟩

theorem literal_run (strict : Bool) (a : Data) :
    measure strict .literal a initial = some (result (afterFirst a)) := by
  cases strict
  · have closed :
        (fun (a : Data) => measure false .literal a initial) =
        (fun (a : Data) => some (result (afterFirst a))) := by kernel_rfl
    exact (congrFun closed a)
  · have closed :
        (fun (a : Data) => measure true .literal a initial) =
        (fun (a : Data) => some (result (afterFirst a))) := by kernel_rfl
    exact (congrFun closed a)

theorem extend_run (strict : Bool) (a b : Data) :
    measure strict .extend b (afterFirst a) = some (result (afterSecond a b)) := by
  cases strict
  · have closed :
        (fun (a b : Data) => measure false .extend b (afterFirst a)) =
        (fun (a b : Data) => some (result (afterSecond a b))) := by kernel_rfl
    exact (congrFun (congrFun closed a) b)
  · have closed :
        (fun (a b : Data) => measure true .extend b (afterFirst a)) =
        (fun (a b : Data) => some (result (afterSecond a b))) := by kernel_rfl
    exact (congrFun (congrFun closed a) b)

theorem construct_run (strict : Bool) (a b c : Data) :
    measure strict .construct c (afterSecond a b) = some (result (afterThird a b c)) := by
  cases strict
  · have closed :
        (fun (a b c : Data) => measure false .construct c (afterSecond a b)) =
        (fun (a b c : Data) => some (result (afterThird a b c))) := by kernel_rfl
    exact (congrFun (congrFun (congrFun closed a) b) c)
  · have closed :
        (fun (a b c : Data) => measure true .construct c (afterSecond a b)) =
        (fun (a b c : Data) => some (result (afterThird a b c))) := by kernel_rfl
    exact (congrFun (congrFun (congrFun closed a) b) c)

theorem preserved_all (a b c : Data) :
    let h := afterThird a b c
    h.node 4 = some a.object ∧ h.node 5 = some b.object ∧ h.node 6 = some c.object ∧
    own h "property" = some (ReferenceDelete.cell (str "foo")) ∧
    own h "count" = some (ReferenceDelete.cell (num 3)) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ObjectAttributes
