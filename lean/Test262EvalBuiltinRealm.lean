import Test262GeneratorMetaRealm
import Test262PropertyHelper
import Test262Globals
import ObjectDelete
import ObjectCallConstruct
import ObjectForInTotal

/-!
ECMA-262 §§18, 19.2.1, 20.2.3 and 20.2.4. The depth-three lookup path is eval, Function.prototype, Object.prototype. The initial projection omits unrelated hidden properties. An empty enumeration never performs assignment to the undeclared loop variable, including in strict mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalBuiltin
open JsProof.Values JsProof.Objects
open GeneratorMeta (V Store World Role fn key num str)

def evalId : ObjectId := 2
def functionProto : Object := fn 0 "" 0
def builtin : Object := fn 1 "eval" 1
def errorCtor : Object := fn 1 "Error" 1 [GeneratorMeta.link 6 false]
def typeError : Object := fn 5 "TypeError" 1 [GeneratorMeta.link 4 false]
def initial : Store :=
  ⟨[{},functionProto,builtin,typeError,{prototype := some 6},errorCtor,{prototype := some 0}],()⟩

def world (h : Store) : World := {
  helpers := .plain, heap := h,
  slots := [(0,.plain),(1,.builtIn),(2,.builtIn),(3,.ctor),(4,.plain),(5,.ctor),(6,.plain),(7,.plain)] }

def lengthKey := key "length"
def prototypeKey := key "prototype"
def lengthDescriptor := Descriptor.data (num 1) false false true

theorem realm :
    Properties.intrinsicArity "eval" = some 1 ∧ initial.node evalId = some builtin ∧
    builtin.own lengthKey = some lengthDescriptor ∧
    builtin.prototype = some 1 ∧ builtin.own prototypeKey = none ∧
    (world initial).has evalId lengthKey = some true ∧
    (world initial).role evalId = Role.builtIn := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem length (call : Calls Unit) :
    Get call initial evalId lengthKey (.object evalId) 1 (.normal (num 1),initial) :=
  ⟨_,.own realm.2.1 realm.2.2.1,.data⟩

theorem no_prototype (call : Calls Unit) :
    Get call initial evalId prototypeKey (.object evalId) 3 (.normal .undef,initial) :=
  ⟨none,.parent realm.2.1 rfl rfl (.parent (o:=functionProto) rfl rfl rfl
    (.missing (o:={}) rfl rfl rfl)),.absent⟩

def shortened := initial.setNode evalId (builtin.erase lengthKey)

theorem delete_then_lookup (call : Calls Unit) (strict : Bool) :
    (Deletion.remove initial evalId lengthKey).map (Deletion.enforce strict) =
      some (.normal true,shortened) ∧
    (world shortened).has evalId lengthKey = some false ∧
    Get call shortened evalId lengthKey (.object evalId) 2 (.normal (num 0),shortened) := by
  have gone : Deletion.remove initial evalId lengthKey = some (.normal true,shortened) :=
    Deletion.remove_iff.mpr (.erase realm.2.1 realm.2.2.1 rfl)
  rw [gone]
  exact ⟨rfl,rfl,_,.parent (o:=builtin.erase lengthKey) rfl rfl rfl
    (.own (o:=functionProto) rfl
      (d:=.data (num 0) false false true) rfl),.data⟩

def trial : V := .primitive (.number .posInfinity)

theorem not_writable (call : Calls Unit) :
    lengthDescriptor = .data (num 1) false false true ∧
    Properties.WriteProbe call initial evalId lengthKey (num 1) trial false initial ∧
    Get call initial evalId lengthKey (.object evalId) 1 (.normal (num 1),initial) :=
  ⟨rfl,⟨initial,num 1,⟨_,.own realm.2.1 realm.2.2.1,.readonly⟩,
    length call,rfl,.inr ⟨rfl,rfl⟩⟩,length call⟩

theorem no_iteration {h : Heap S} {i : ObjectId} (body : ForIn.Body S)
    (terminates : ForIn.Ends h (ForIn.start i) fuel)
    (hidden : ∀ name, ¬ ForIn.Visible h (some i) name) :
    ForIn.Walk body h (ForIn.start i) [] h := by
  obtain ⟨keys,run⟩ := terminates
  have silent := ForIn.sound run
  have none : keys = [] := by
    cases keys with
    | nil => rfl
    | cons k ks => exact False.elim (hidden k ((silent.exact i).2.2 k |>.mp (.head _)))
  cases none
  -- A list with no emitted names cannot call the body.
  suffices ∀ h c t, ForIn.Walk (S:=S) ForIn.still h c [] t →
      ForIn.Walk body h c [] t from this h (ForIn.start i) h silent
  intro first cursor final w
  generalize empty : ([] : List Text) = keys at w
  induction w with
  | done end_ => exact .done end_
  | skip s _ ih => exact .skip s (ih empty)
  | emit _ _ _ _ => cases empty

theorem no_keys (body : ForIn.Body Unit) : ForIn.Walk body initial (ForIn.start evalId) [] initial := by
  have run : ForIn.run ForIn.still 8 initial (ForIn.start evalId) = some ([],initial) := rfl
  apply no_iteration body ⟨[],run⟩
  intro name seen
  cases ((ForIn.sound run).exact evalId).2.2 name |>.mpr seen

end JsProof.Test262.EvalBuiltin
