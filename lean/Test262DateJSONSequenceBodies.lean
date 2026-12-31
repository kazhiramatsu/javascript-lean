import Test262DateJSONSequenceObjects
import ObjectArrayCreate

/-! Closures have no data arguments. Checked bodies enforce receiver, empty arguments, assignment order and a distinct captured identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

def called (h : H) (b : Bool) : H :=
  {h with extra:={h.extra with called:=.flag b}}

def asserted (h : H) (b : Bool) : H :=
  {h with extra:={h.extra with asserted:=.flag b}}

def push (h : H) (i : ObjectId) (self : V) (args : List V) : H :=
  {h with extra:={h.extra with events:=⟨i,self,args⟩::h.extra.events}}

def returns (h : H) (self : V) (args : List V) : Return → Option Out
  | .primitive x => some (.normal (.primitive x),h)
  | .object => some (.normal (.object h.nodes.length),(h.allocate empty).2)
  | .array => do
    let a ← Arrays.literal (some 8) []
    return (.normal (.object h.nodes.length),(h.allocate a).2)
  | .captured => do
    let o ← h.extra.original
    let obj ← h.extra.result
    guard (self = .object o)
    guard (args = [])
    return (.normal (.object obj),h)

theorem captured_result {h self args out}
    (ok : returns h self args .captured = some out) :
    ∃ o obj, h.extra.original = some o ∧ h.extra.result = some obj ∧
      self = .object o ∧ args = [] ∧ args.head?.getD .undef = .undef ∧
      args.length = 0 ∧ out = (.normal (.object obj),h) := by
  obtain ⟨o,original,t⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨obj,result,t⟩ := Assign.bind_some_iff.mp t
  obtain ⟨_,this,t⟩ := Assign.bind_some_iff.mp t
  obtain ⟨_,length,t⟩ := Assign.bind_some_iff.mp t
  have eq := guarded length
  cases eq
  cases t
  exact ⟨o,obj,original,result,guarded this,rfl,rfl,rfl,rfl⟩

def errorObject (msg : Text) :=
  ({prototype:=some 20} : Object).put (key "message")
    (.data (.primitive (.text msg)) true false true)

def supply (h : H) (verify : Bool) : Option H :=
  if verify then
    if same h.extra.called (.flag true) && same h.extra.asserted (.flag false)
      then some (asserted h true) else none
  else some h

theorem supplied {h t} (ok : supply h true = some t) :
    Harness.Returns (some true) h.extra.called (.flag true) ∧
    t.extra.called = h.extra.called ∧ t.extra.asserted = .flag true := by
  change (if _ then some (asserted h true) else none) = some t at ok
  split at ok
  · next did =>
    cases ok
    exact ⟨compared (Bool.and_eq_true_iff.mp did).1,rfl,rfl⟩
  · cases ok

def execute (h : H) (self : V) (args : List V) : Code → Option Out
  | .method notify result => returns (if notify then called h true else h) self args result
  | .raises n => some (.throwValue (num n),h)
  | .bomb msg => some (.throwValue (.object h.nodes.length),(h.allocate (errorObject msg)).2)
  | .supplies verify d => do
    let t ← supply h verify
    return (.normal (.object t.nodes.length),closure t false (.primitive d))

def perform (h : H) (i : ObjectId) (self : V) (args : List V) (c : Code) : Option Out :=
  if args = [] then execute (push h i self args) self args c else none

theorem perform_empty {h i self args c out} (ok : perform h i self args c = some out) :
    args = [] ∧ execute (push h i self []) self [] c = some out ∧
    (push h i self []).extra.events = ⟨i,self,[]⟩::h.extra.events := by
  unfold perform at ok
  split at ok
  · next eq => cases eq; exact ⟨rfl,ok,rfl⟩
  · cases ok

theorem thrown (h i self n) :
    perform h i self [] (.raises n) = some (.throwValue (num n),push h i self []) ∧
    (push h i self []).extra.called = h.extra.called := ⟨rfl,rfl⟩

end JsProof.Test262.DateJSONSequence
