import JModelStackTables
import Test262StackAccess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.StackAccessors
open Test262 JsProof.Values
open Test262.ErrorFamily (Family)
open Test262.StackAccess (Store)
open Test262.StackProbe (group)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {h t : Store} {fs : List Family}

open JsProof.Values (Text)
open JsProof.Objects (ObjectId)
open Test262.GlobalVisibility (ascii)
open Test262.StackAccess (V key home Realm getter setter callbacks getStack Render)
open Test262.ErrorIdentity (place isError)

namespace Reads
open Test262.StackGetter

def create (a : Store) (tag : StackGetter.Origin) (index : ObjectId) (t : Store) :=
  index = a.nodes.length ∧ t = (place a false tag.view).2

theorem built {tags ids} :
    Build h tags t ids ↔ Series.Rows create h tags t ids := by
  induction tags generalizing h ids with
  | nil =>
    rw [Series.rows_empty]
    exact ⟨fun p => (by cases p; exact ⟨rfl,rfl⟩),(by rintro ⟨rfl,rfl⟩; exact .done)⟩
  | cons tag rest ih =>
    rw [Series.rows_cons]
    constructor
    · intro p
      cases p with
      | cons tail => exact ⟨_,_,_,⟨rfl,rfl⟩,ih.mp tail,rfl⟩
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,path,rfl⟩
      exact .cons (ih.mpr path)

def clean (a : Store) (i : ObjectId) :=
  ∀ render, getStack render a (.object i) = (.normal .undef,a)

def plain (msg : Text) :=
  ∃ t ids, Series.Rows create StackAccess.start origins t ids ∧ ids.length = 16 ∧
    Series.Inspect clean t ids ∧ Imposters t msg

theorem plain_iff {msg} : Plain msg ↔ plain msg := by
  simp only [Plain,plain,built,Series.inspect_each,clean]

def trap (a : Store) (r : Render) (b : Store) :=
  Objects.Proxies.get (Trap.hooks r) (callbacks r) a Trap.proxy key (.object Trap.proxy) =
    some (.normal .undef,b)

def forwarded (x y : Text) :=
  let h := Trap.withFirst x
  let m := Trap.second x y
  let f := Trap.final x y
  clean h (StackAccess.start.nodes.length + 2) ∧ isError h (.object StackAccess.start.nodes.length) = true ∧
    (∀ r, Series.Path trap m [r] (Trap.tick m)) ∧
    (Trap.tick m).node Trap.countAt = some (Trap.cell 1) ∧
    f.node Trap.countAt = some (Trap.cell 1) ∧ clean f (Trap.proxy+3)

theorem proxy_iff {x y} : Trap.Checked x y ↔ forwarded x y := by
  simp only [Trap.Checked,forwarded,Series.one,trap,clean]

def program (m : StackGetter.Mode) (p : StackGetter.Program) :=
  StackAccess.Visible .get ∧
    match p with
    | .foreign x y a f b => m = .foreign ∧ a = ascii "string" ∧ f = ascii "function" ∧
        b = ascii "string" ∧ Across x y
    | .plain msg => m = .plain ∧ plain msg
    | .proxy x y n => m = .proxy ∧ n = 1 ∧ forwarded x y

theorem reader {m p} : Observed m p ↔ program m p := by
  cases p <;> simp only [Observed,program,plain_iff,proxy_iff]

theorem file {m} : Pass m strict src ↔ Accepted sys s lex parse strict src (program m) :=
  Series.file (fun _ => reader)

end Reads

namespace Access
open Test262.StackAccess
open Test262.ErrorRender (text)

def rejected (r : Role) (render : Render) (arg : Text) (a : Store) (x : V) :=
  invoke r render a x arg = (.typeError,a)

theorem loop {r render arg xs n} :
    Loop r render h arg xs n ↔ n = xs.length ∧ Series.Inspect (rejected r render arg) h xs := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact ⟨rfl,Series.inspect_empty⟩
    · rintro ⟨rfl,_⟩
      exact .done
  | cons x xs ih =>
    rw [Series.inspect_cons]
    constructor
    · intro ok
      cases ok with
      | step first later =>
        obtain ⟨rfl,tail⟩ := ih.mp later
        exact ⟨rfl,first,tail⟩
    · rintro ⟨rfl,first,tail⟩
      exact .step first (ih.mpr ⟨rfl,tail⟩)

def assign (a : Store) (v : Text) (t : Store) :=
  setStack unused a home (.object home) (text v) = some (.typeError,t)

def guard (x y : Text) :=
  Visible .set ∧ Series.Path assign StackAccess.start [x] StackAccess.start ∧
    (∀ render, Objects.Set (callbacks render) StackAccess.start home key (text y) (.object home) 1 (.typeError,StackAccess.start)) ∧
    Realm.local_.prototype.own key = some (.accessor (some getter) (some setter) false true) ∧
    Visible .get ∧ Visible .set

def program (m : StackAccess.Mode) : StackAccess.Program → Prop
  | .ctor role b => m = role.constructMode ∧ RejectedCtor role b
  | .bad role tag msg v => m = role.mode ∧ tag = ascii "function" ∧ Visible role ∧
      (∀ render, 8 = (receivers msg).length ∧
        Series.Inspect (rejected role render v) StackAccess.start (receivers msg)) ∧ (role = .set → Extra StackAccess.start)
  | .guardHome x y g p => m = .set ∧ g = ascii "function" ∧ p = ascii "function" ∧ guard x y

theorem accessor {m p} : Observed m p ↔ program m p := by
  cases p <;> simp only [Observed,program,loop,Protected,guard,assign,Series.one]

theorem file {m} : Pass m strict src ↔ Accepted sys s lex parse strict src (program m) :=
  Series.file (fun _ => accessor)

end Access
end JsProof.JSCert.Registered.StackAccessors
