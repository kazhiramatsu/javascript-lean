import Test262ThrowTypeHeap
import Test262Assert

/-! The property helper deletes the configurable length. Reuse the
existing ordinary read, failed assignment and deletion judgments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProtoFields
open Objects
open Values (Datum Text)
open ThrowType (ascii)
open ThrowType (Name Side Accessors Invocation Store invoke proto)

def key (s : String) : Key := .string (ascii s)
def num (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def prototype := key "prototype"
def lengthKey := key "length"
def original := Descriptor.data (num 0) false false true
def parent := ThrowType.parent

def restricted (a : Accessors) :=
  ThrowType.addRestricted {prototype:=some parent} a

def full (a : Accessors) := (restricted a).put lengthKey original

def ctor : Object :=
  ({prototype:=some proto} : Object).put prototype (.data (.object proto) false false false)

def initial (a : Accessors) :=
  (((ThrowType.initial a).setNode proto (full a)).allocate ctor).2

def after (a : Accessors) (events : List Invocation) : Store :=
  let h := (initial a).setNode proto ((full a).erase lengthKey)
  {h with extra:=events}

def Resolves (m : Store) :=
  ∀ call, Get call m 8 prototype (.object 8) 1 (.normal (.object proto),m)

theorem resolves (a : Accessors) (events : List Invocation) :
    Resolves (initial a) ∧ Resolves (after a events) :=
  ⟨fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

theorem tested (a : Accessors) :
    Test262.Properties.Probed invoke (initial a) proto lengthKey (num 0) (num 1) false
      (after a []) := by
  let m := initial a
  have node : m.node proto = some (full a) := rfl
  have own : (full a).own lengthKey = some original := Object.own_put _ _ _
  have write : Test262.Properties.WriteProbe invoke m proto lengthKey (num 0) (num 1) false m :=
    ⟨m,num 0,⟨_,.own node own,.readonly⟩,⟨_,.own node own,.data⟩,rfl,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨done,last,missing⟩ := Test262.Properties.delete_present node own rfl
  exact ⟨full a,m,full a,_,node,own,⟨_,.own node own,.data⟩,Test262.Properties.hidden node own,
    write,node,own,done,last,missing⟩

theorem erased (a : Accessors) (log : List Invocation) :
    (after a log).node proto = some (restricted a) ∧
    (restricted a).own lengthKey = none := ⟨rfl,rfl⟩

end JsProof.Test262.FunctionProtoFields
