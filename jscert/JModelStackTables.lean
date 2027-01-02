import JModelStackVisit
import JModelSeriesData
import Test262StackTable
import Test262StackGetter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.StackTables
open Test262 JsProof.Values
open Test262.ErrorFamily (Family)
open Test262.StackAccess (Store)
open Test262.StackProbe (group)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {h t : Store} {fs : List Family}

open Test262.ErrorIdentity (kinds place)
open JsProof.Values (Text)
open Test262.StackData (One Spec)

namespace Native
open Test262.StackNative

def allocated (a : Store) (k : ErrorIdentity.Kind) (e : Entry) (u : Store) :=
  ∃ i j, Pair a k i j u ∧ e = ⟨k,i,j⟩

theorem table {ks rows} :
    Table h ks t rows ↔ Series.Rows allocated h ks t rows := by
  induction ks generalizing h rows with
  | nil =>
    rw [Series.rows_empty]
    exact ⟨fun p => (by cases p; exact ⟨rfl,rfl⟩), (by rintro ⟨rfl,rfl⟩; exact .done)⟩
  | cons k ks ih =>
    rw [Series.rows_cons]
    constructor
    · intro path
      cases path with
      | cons x y => exact ⟨_,_,_,⟨_,_,x,rfl⟩,ih.mp y,rfl⟩
    · rintro ⟨u,e,rest,⟨i,j,x,rfl⟩,y,rfl⟩
      exact .cons x (ih.mpr y)

theorem checked {rows} : Checked h rows ↔ Series.Inspect Check h rows := by
  induction rows with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .done⟩
  | cons row rest ih =>
    rw [Series.inspect_cons]
    constructor
    · intro path
      cases path with
      | cons x y => exact ⟨x,ih.mp y⟩
    · exact fun ⟨x,y⟩ => .cons x (ih.mpr y)

def across (x : StackNative.Test) :=
  ∃ t, Series.Path (StackNative.Step x) x.initial group t ∧ x.Ready t

def execute : StackNative.Program → Prop
  | .native x _ => across x
  | .shadow msg v .. => across (.shadow msg v)
  | .inherited msg .. => across (.derived msg)
  | .prototypes =>
    Series.Inspect Accessed StackAccess.start kinds ∧
      (∀ r, Objects.Get (StackAccess.callbacks r) StackAccess.start StackAccess.home StackAccess.key
        (.object StackAccess.home) 1 (.normal .undef,StackAccess.start))
  | .instances .. => ∃ t rows, Series.Rows allocated StackAccess.start kinds t rows ∧
      rows.length = 9 ∧ Series.Inspect Check t rows

theorem observed {p} : Run p ↔ execute p := by
  cases p with
  | native | shadow | inherited =>
    simp only [Run,Executes,execute,across,StackVisit.Native.loop]
  | prototypes => exact and_congr Series.inspect_each.symm Iff.rfl
  | instances => simp only [Run,Instances,execute,table,checked]

theorem file {native} :
    Pass native strict src ↔ Accepted sys s lex parse strict src
      (fun p => native = true ∧ StackAccess.Visible .get ∧ check p ∧ execute p) :=
  Series.file (fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed)

end Native

namespace Table
open Test262.StackTable
open Test262.StackNative (Born)

def make (a : Store) (k : K) (r : Row) (b : Store) :=
  ∃ i, Born a k true i b ∧ r = metadata k i

theorem created {ks rows} : StackTable.Table h ks t rows ↔ Series.Rows make h ks t rows := by
  induction ks generalizing h rows with
  | nil =>
    rw [Series.rows_empty]
    exact ⟨fun p => (by cases p; exact ⟨rfl,rfl⟩), (by rintro ⟨rfl,rfl⟩; exact .done)⟩
  | cons k ks ih =>
    rw [Series.rows_cons]
    constructor
    · intro p
      cases p with
      | more first rest => exact ⟨_,_,_,⟨_,first,rfl⟩,ih.mp rest,rfl⟩
    · rintro ⟨_,_,_,⟨_,first,rfl⟩,rest,rfl⟩
      exact .more first (ih.mpr rest)

def read (x : One) (a : Store) (r : Row) := Verified a x r

theorem visits {x rows} : Visits h x rows ↔ Series.Inspect (read x) h rows := by
  induction rows with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .done⟩
  | cons r rest ih =>
    rw [Series.inspect_cons]
    constructor
    · intro p
      cases p with
      | more first last => exact ⟨first,ih.mp last⟩
    · exact fun ⟨a,b⟩ => .more a (ih.mpr b)

def observed : StackTable.Program → Prop
  | .instances before x tail =>
    before = false ∧ Agrees x ∧ ∃ t rows, Series.Rows make StackAccess.start kinds t rows ∧ StackProbe.Frame t ∧
      rows.length = 9 ∧ rows.Pairwise (fun a b => a.id < b.id) ∧
      Series.Inspect (read x) t rows ∧
      ∃ u, Series.Path StackVisit.Data.literal t [(.plain,tail)] u ∧
        tail.expected = Spec.fresh tail.value ∧ StackProbe.Frame u
  | .prototypes x =>
    let rows := selected kinds
    Agrees x ∧ Select kinds rows ∧ rows.length = 8 ∧ Series.Inspect (read x) StackAccess.start rows

theorem facts {helper p} : Observed helper p ↔
    helper = true ∧ StackAccess.Visible .set ∧ observed p := by
  cases p <;> simp only [Observed,observed,Instances,Prototypes,created,visits,
    Series.one,StackVisit.Data.literal]

theorem file {helper} :
    Pass helper strict src ↔ Accepted sys s lex parse strict src
      (fun p => helper = true ∧ StackAccess.Visible .set ∧ observed p) :=
  Series.file (fun _ => facts)

end Table

end JsProof.JSCert.Registered.StackTables
