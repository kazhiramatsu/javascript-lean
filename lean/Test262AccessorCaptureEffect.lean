import Test262AccessorCaptureRead

/-!
Each calculated property name updates the external underscore first, converts a temporary singleton array, then installs one accessor. The captured setter cell is independent of that global.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCapture
open Values (Text Datum Number)
open Objects
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Prim Expression Item Assertion Assignment State)

open Classes.WithComputed (Stage observe)

structure Point where
  underscore : Datum
  objects : Stage

def atom (s : Text) := Expression.atom (.literal (.text s))

def item (key : Text) (value : Option Text) : Item :=
  ⟨false,atom key,match value with
    | some returned => .function .getter (.text returned)
    | none => .capture "param"⟩

def assign (s : Point) (name : Text) := {s with underscore := Datum.text name}

def add (s : Point) (e : Concat) (body : Option Text) : Option Point := do
  let value := e.value
  guard (value.length ≤ 9007199254740991)
  let s := assign s value
  let (.normal (.primitive (.text key)),_) ←
    ArrayJoin.stringify Single.dispatch (Single.box value) (.object 0) | none
  let objects ← s.objects.step (item key body)
  pure {s with objects}

theorem guarded {p : Prop} [Decidable p] {v}
    (ok : (guard p : Option Unit) = some v) : p := by
  by_cases h : p
  · exact h
  · simp only [guard,h,ite_false] at ok
    cases ok

def Added (s : Point) (e : Concat) (body : Option Text) (next : Point) : Prop :=
  let name := e.value
  let assigned := assign s name
  next.underscore = .text name ∧
    ArrayJoin.Stringifies Single.dispatch (Single.box name) (.object 0)
      (.normal (.primitive (.text name)),Single.box name) ∧
    assigned.objects.step (item name body) = some next.objects

theorem added {s e body next} (ok : add s e body = some next) : Added s e body next := by
  unfold add at ok
  obtain ⟨_,len,ok⟩ := splitBind ok
  obtain ⟨_,dispatch,ok⟩ := splitBind ok
  rw [Single.dispatches _ (guarded len)] at dispatch
  cases dispatch
  obtain ⟨_,updated,ok⟩ := splitBind ok
  cases ok
  exact ⟨rfl,(Single.conversion _ (guarded len)).1,updated⟩

def readKey (p : Program) :=
  Classes.WithComputed.Actual.access (.binding "obj") (atom p.first) false .get

def writeKey (p : Program) :=
  Classes.WithComputed.Actual.access (.binding "obj") (atom p.second) false (.assign (.text p.rhs))

def use (p : Program) (s : Classes.WithComputed.State) : Option Classes.WithComputed.State := do
  let (v,before) ← observe s (readKey p)
  guard (v = .text p.expected)
  let (r,after) ← observe before (writeKey p)
  guard (r = .text p.rhs)
  guard (after.heap.extra.cell = .text p.rhs)
  let (captured,final) ← observe after (.binding "stringSet")
  guard (captured = .text p.saved)
  pure final

def Observed (p : Program) (s final : Classes.WithComputed.State) : Prop :=
  ∃ before after,
    observe s (readKey p) = some (.text p.expected,before) ∧
    observe before (writeKey p) = some (.text p.rhs,after) ∧
    after.heap.extra.cell = .text p.rhs ∧
    observe after (.binding "stringSet") = some (.text p.saved,final)

theorem observed {p s last} (ok : use p s = some last) : Observed p s last := by
  obtain ⟨⟨v,before⟩,first,ok⟩ := splitBind ok
  obtain ⟨_,read,ok⟩ := splitBind ok
  obtain ⟨⟨r,after⟩,put,ok⟩ := splitBind ok
  obtain ⟨_,rhs,ok⟩ := splitBind ok
  obtain ⟨_,cell,ok⟩ := splitBind ok
  obtain ⟨⟨x,out⟩,saved,ok⟩ := splitBind ok
  obtain ⟨_,expected,ok⟩ := splitBind ok
  cases ok
  exact ⟨before,after,guarded read ▸ first,guarded rhs ▸ put,guarded cell,guarded expected ▸ saved⟩

end JsProof.Test262.AccessorCapture
