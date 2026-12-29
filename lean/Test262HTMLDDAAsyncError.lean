import Test262HTMLDDAAsyncAcquire

/-! The message appended to an assertion is evaluated even on a
successful comparison. Keep the implementation-defined text arbitrary
and account for its length and the optional colon separately. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAAsync
open Objects
open Values (Text)
open HTMLDDAGetMethod
open GeneratorMeta (V key)

def typeCtor : ObjectId := 5
def rangeCtor : ObjectId := 6
def errorProto : ObjectId := 7
def typeProto : ObjectId := 8
def nativeName : Text := Assignments.ascii "TypeError"

def prototypes : World := {received with nodes := received.nodes ++ [
    {},{},{prototype := some root},
    {prototype := some errorProto,properties := [
      (key "constructor",.data (.object typeCtor) true false true),
      (key "name",.data (.primitive (.text nativeName)) true false true),
      (key "message",.data (.primitive (.text [])) true false true)]}]}

def thrown (msg : Text) : Object := {prototype := some typeProto,properties :=
    [(key "message",.data (.primitive (.text msg)) true false true)]}
def heap (msg : Text) := (prototypes.allocate (thrown msg)).2

def projected (msg : Text) (name : String) (v : V) :=
  Get handler (heap msg) errorId (key name) (.object errorId) (heap msg).nodes.length
    (.normal v,heap msg)

theorem fields (msg : Text) :
    prototypes.allocate (thrown msg) = (errorId,heap msg) ∧
    projected msg "constructor" (.object typeCtor) ∧
    projected msg "name" (.primitive (.text nativeName)) ∧
    projected msg "message" (.primitive (.text msg)) ∧
    (heap msg).extra = [.call (.object iter) []] :=
  ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

def rendered (msg : Text) := match msg with
  | [] => nativeName
  | _::_ => nativeName ++ [58,32] ++ msg

def NativeMessage (msg : Text) : Prop := msg.length + 1024 ≤ 9007199254740991
def Prompt (p : Program) : Prop := p.width + 11 ≤ 1024

theorem room {msg : Text} {p : Program} (native : NativeMessage msg) (short : Prompt p) :
    p.width + (rendered msg).length ≤ 9007199254740991 := by
  refine Nat.le_trans ?_ native
  cases msg with
  | nil =>
    change p.width + 9 ≤ 1024
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 9 ≤ 11) _) short
  | cons c cs =>
    unfold rendered
    rw [List.length_append]
    change p.width + (11 + (c::cs).length) ≤ _
    rw [← Nat.add_assoc,Nat.add_comm (p.width+11)]
    exact Nat.add_le_add_left short _

def expected (p : Program) := if p.typeError then typeCtor else rangeCtor

def test (p : Program) (msg : Text) : Option Bool := do
  let h := heap msg
  let (.normal (.object ctor),_) ← Objects.get handler h errorId (key "constructor")
    (.object errorId) h.nodes.length | none
  guard (p.width + (rendered msg).length ≤ 9007199254740991)
  return decide (ctor = expected p)

theorem comparison {msg : Text} {p : Program} (native : NativeMessage msg) (short : Prompt p) :
    test p msg = some p.typeError := by
  have bound := room native short
  have ok : guard (p.width + (rendered msg).length ≤ 9007199254740991) = (some () : Option Unit) :=
    by simp [guard,bound]
  unfold test
  change (do
    let _ ← guard (p.width + (rendered msg).length ≤ 9007199254740991)
    pure (decide (typeCtor = expected p)) : Option Bool) = _
  rw [ok]
  cases p with
  | mk b n => cases b <;> rfl

end JsProof.Test262.HTMLDDAAsync
