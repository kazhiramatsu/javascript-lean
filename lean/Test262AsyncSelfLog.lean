import Test262AsyncSelfRealm

/-!
Lexical capture and Array.prototype.push on the same heap. An independent expected array must have the same values at every own index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)

def bind (name : String) (v : V) (h : World) :=
  {h with extra := {h.extra with lexical := (name,v)::h.extra.lexical}}

def newArray (values : List V) (h : World) : Option (ObjectId × World) := do
  let a ← Arrays.literal (some 35) (values.map some)
  pure (h.allocate a)

def prepareLog (name : String) (h : World) : Option World := do
  let (i,t) ← newArray [] h
  pure (bind name (.object i) t)

def projection (h : World) (i : ObjectId) : SearchEffects.Realm :=
  ⟨h.nodes,{base := {arrays := [i]}}⟩

def push (strict : Bool) (name : String) (v : V) (h : World) : Option World := do
  let .object i ← fetch strict name h | none
  guard (property h (.object i) "push" = some (.object 36))
  let (.normal _,t) ← ArrayUpdate.invoke ResourceEffect.Log.ops (projection h i)
    ⟨.ends .push,.object i,[v]⟩ 24 | none
  pure {h with nodes := t.nodes}

def Pushed (strict : Bool) (name : String) (v : V) (h u : World) : Prop :=
  ∃ i n length t, fetch strict name h = some (.object i) ∧
    property h (.object i) "push" = some (.object 36) ∧
    ArrayUpdate.Executes ResourceEffect.Log.ops (projection h i)
      ⟨.ends .push,.object i,[v]⟩ (.normal length,t) n ∧ n ≤ 24 ∧
    u.nodes = t.nodes ∧ u.extra = h.extra

theorem pushed {strict name v h t} (ok : push strict name v h = some t) :
    Pushed strict name v h t := by
  obtain ⟨value,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases value <;> try cases rest; done
  obtain ⟨_,access,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,u⟩,step,last⟩ := Assign.bind_some_iff.mp rest
  cases c <;> cases last
  obtain ⟨n,exec,le⟩ := ArrayUpdate.invoke_iff.mp step
  exact ⟨_,n,_,u,read,gate.mp access,exec,le,rfl,rfl⟩

def dense (h : World) (i : ObjectId) (xs : List V) : Option Unit := do
  guard (property h (.object i) "length" = some (num xs.length))
  let o ← h.node i
  guard (ResourceEffect.Log.dense 0 xs o)

structure Dense (h : World) (i : ObjectId) (xs : List V) : Prop where
  length : property h (.object i) "length" = some (num xs.length)
  all : ∃ o, h.node i = some o ∧ ∀ n v, ResourceEffect.Log.element xs n = some v →
    o.own (Assign.indexKey n) = some (.fresh v)

theorem read_all {h i xs} (ok : dense h i xs = some ()) : Dense h i xs := by
  obtain ⟨_,len,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,last⟩ := Assign.bind_some_iff.mp rest
  refine ⟨gate.mp len,o,node,?_⟩
  intro n v atIndex
  have hit := ResourceEffect.Log.present (gate.mp last) n v atIndex
  rw [Nat.zero_add] at hit
  exact hit

def compare (strict : Bool) (name : String) (xs : List V) (h : World) : Option World := do
  let .object i ← fetch strict name h | none
  let (j,t) ← newArray xs h
  guard (i ≠ j)
  dense t i xs
  dense t j xs
  pure t

def Compared (strict : Bool) (name : String) (xs : List V) (h t : World) : Prop :=
  ∃ i j, fetch strict name h = some (.object i) ∧ newArray xs h = some (j,t) ∧
    i ≠ j ∧ Dense t i xs ∧ Dense t j xs

theorem compared {strict name xs h t} (ok : compare strict name xs h = some t) :
    Compared strict name xs h t := by
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases v <;> try cases rest; done
  obtain ⟨⟨j,u⟩,new,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ne,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,right,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨_,j,read,new,gate.mp ne,read_all left,read_all right⟩

end JsProof.Test262.AsyncSelf
