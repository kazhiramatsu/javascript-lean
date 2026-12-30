import Test262StackNativeMake

/-!
The constructor helper populates an ordered array before the observation loop begins. The table retains pair identities on the final heap. Each of the four observations permits an independent implementation-defined string. Prototypes have no instance slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

structure Entry where
  kind : ErrorIdentity.Kind
  first : ObjectId
  second : ObjectId

def Entry.array (t : Entry) :=
  Arrays.build (some 4) 3 [some (text (ascii t.kind.name)),some (.object t.first),some (.object t.second)]

theorem Entry.index (t : Entry) :
    t.array.own (Assign.indexKey 0) = some (.fresh (text (ascii t.kind.name))) ∧
    t.array.own (Assign.indexKey 1) = some (.fresh (.object t.first)) ∧
    t.array.own (Assign.indexKey 2) = some (.fresh (.object t.second)) := ⟨rfl,rfl,rfl⟩

inductive Table : Store → List ErrorIdentity.Kind → Store → List Entry → Prop where
  | done : Table h [] h []
  | cons : Pair h k i j u → Table u ks t rows → Table h (k::ks) t (⟨k,i,j⟩::rows)

theorem Table.size (ok : Table h ks t rows) : rows.length = ks.length := by
  induction ok with
  | done => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Table.keeps (ok : Table h ks t rows) : Extends h t := by
  induction ok with
  | done => exact .refl _
  | cons pair _ ih => exact pair.keeps.trans ih

def Direct (h : Store) (id : ObjectId) (render : Render) :=
  getStack render h (.object id) = (.normal (text (render h id)),h)

structure Check (h : Store) (row : Entry) : Prop where
  fresh : row.first ≠ row.second
  compare : ∀ r s t u, Direct h row.first r ∧
    Get (callbacks s) h row.first key (.object row.first) (reads row.kind)
      (.normal (text (s h row.first)),h) ∧
    Direct h row.second t ∧ Direct h row.first u

theorem Pair.after (p : Pair h k i j u) (growth : Extends u t) : Check t ⟨k,i,j⟩ := by
  obtain ⟨v,x,y⟩ := p.first
  have more := y.keeps.trans growth
  have first := (more.brand i x.fresh.2).trans x.marked
  have second := (growth.brand j y.fresh.2).trans y.marked
  exact ⟨Nat.ne_of_lt p.distinct,fun _ _ _ _ =>
    ⟨hasString first _,brandGet (keepLookup more x.chain) first _,hasString second _,hasString first _⟩⟩

inductive Checked (h : Store) : List Entry → Prop where
  | done : Checked h []
  | cons : Check h row → Checked h rows → Checked h (row::rows)

theorem Table.observed (ok : Table h ks t rows) : Checked t rows := by
  induction ok with
  | done => exact .done
  | cons pair tail ih => exact .cons (pair.after tail.keeps) ih

theorem table (ok : Frame h) (ks : List ErrorIdentity.Kind) : ∃ t rows, Table h ks t rows := by
  induction ks generalizing h with
  | nil => exact ⟨h,[],.done⟩
  | cons k ks ih =>
    obtain ⟨i,j,u,p⟩ := createPair ok k
    obtain ⟨t,rows,more⟩ := ih p.frame
    exact ⟨t,_,.cons p more⟩

def Accessed (h : Store) (k : ErrorIdentity.Kind) :=
  let p := Target.here.proto k
  Get unused h (Target.here.ctor k) prototypeKey (.object (Target.here.ctor k)) 1
    (.normal (.object p),h) ∧
  ∀ r, getStack r h (.object p) = (.normal .undef,h)

theorem prototype (ok : Frame h) (k : ErrorIdentity.Kind) : Accessed h k :=
  ⟨(corePrototypes ok k).1,fun r => accessPrototypes ok r k⟩

def Prototypes :=
  (∀ k ∈ ErrorIdentity.kinds, Accessed start k) ∧
    (∀ render, Get (callbacks render) start home key (.object home) 1 (.normal .undef,start))

theorem prototypes : Prototypes :=
  ⟨fun k _ => prototype initial k, StackAccess.home_get .local_⟩

def Instances := ∃ t rows, Table start ErrorIdentity.kinds t rows ∧ rows.length = 9 ∧ Checked t rows

theorem instances : Instances := by
  obtain ⟨t,rows,ok⟩ := table initial ErrorIdentity.kinds
  exact ⟨t,rows,ok,ok.size,ok.observed⟩

end JsProof.Test262.StackNative
